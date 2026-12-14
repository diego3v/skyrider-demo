import csv
import datetime
import io
import json
import os
import re
import sqlite3
import zipfile
from urllib.parse import quote
from flask import Flask, redirect, render_template_string, request, send_from_directory, url_for

# --- Embedded Telemetry & CHT Diagnostics Engine (v98) ---
def f_to_c(f_val):
    if f_val is None:
        return None
    return (float(f_val) - 32.0) * 5.0 / 9.0


def c_to_f(c_val):
    if c_val is None:
        return None
    return (float(c_val) * 9.0 / 5.0) + 32.0


def df_to_dc(df_val):
    if df_val is None:
        return None
    return float(df_val) * 5.0 / 9.0


def dc_to_df(dc_val):
    if dc_val is None:
        return None
    return float(dc_val) * 9.0 / 5.0


def norm_iso_date(val):
    if val is None:
        return None
    if isinstance(val, datetime.datetime):
        return val.date().isoformat()
    if isinstance(val, datetime.date):
        return val.isoformat()
    if isinstance(val, datetime.time):
        return None
    s = str(val).strip()
    if not s or s in ("-", "00:00:00"):
        return None
    for fmt in ("%Y-%m-%d", "%d/%m/%Y", "%d/%m/%y", "%m/%d/%Y"):
        try:
            return datetime.datetime.strptime(s[:10], fmt).date().isoformat()
        except ValueError:
            pass
    return s[:10]


def is_valid_iso_date(s):
    if not s:
        return False
    m = re.match(r"^(\d{4})-(\d{2})-(\d{2})$", str(s).strip())
    if not m:
        return False
    try:
        datetime.date(int(m.group(1)), int(m.group(2)), int(m.group(3)))
        return True
    except ValueError:
        return False


def extract_dt_from_filename(fname):
    if not fname:
        return None, None
    s = str(fname)
    m = re.search(r"(\d{4})[-_]?(\d{2})[-_]?(\d{2})(?:[T_ -](\d{2})[:_]?(\d{2})(?::?(\d{2}))?)?", s)
    if not m:
        return None, None
    y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
    try:
        dt_str = datetime.date(y, mo, d).isoformat()
    except ValueError:
        return None, None
    tm_str = None
    if m.group(4) and m.group(5):
        hh, mm = int(m.group(4)), int(m.group(5))
        if 0 <= hh <= 23 and 0 <= mm <= 59:
            tm_str = f"{hh:02d}:{mm:02d}"
    return dt_str, tm_str


def sanitize_recorded_at(recorded_at, source_file=None, fallback_to=None):
    raw = str(recorded_at or "").strip()
    parts = raw.split()
    d_cand = parts[0] if len(parts) >= 1 else ""
    t_cand = parts[1] if len(parts) >= 2 else ""

    norm_d = norm_iso_date(d_cand) if d_cand and d_cand.lower() not in ("lcl", "date") else None
    if not is_valid_iso_date(norm_d):
        norm_d = None

    m_t = re.match(r"^(\d{1,2}):(\d{2})(?::\d{2})?$", t_cand)
    norm_t = None
    if m_t:
        hh, mm = int(m_t.group(1)), int(m_t.group(2))
        if 0 <= hh <= 23 and 0 <= mm <= 59:
            norm_t = f"{hh:02d}:{mm:02d}"

    fn_d, fn_t = extract_dt_from_filename(source_file)
    final_d = norm_d or fn_d or datetime.date.today().isoformat()
    final_t = (
        norm_t
        or (fallback_to if (fallback_to and re.match(r"^\d{1,2}:\d{2}$", str(fallback_to).strip())) else None)
        or fn_t
        or "00:00"
    )
    if re.match(r"^\d{1,2}:\d{2}$", final_t):
        h_p, m_p = final_t.split(":")
        final_t = f"{int(h_p):02d}:{int(m_p):02d}"
    return f"{final_d} {final_t}"


def evaluate_telemetry_alert_level(
    cht_max_c,
    egt_max_c,
    op_psi,
    ot_c,
    bus_v,
    baseline_delta_pct,
    has_multi_source_confirm=False,
):
    limit_breach = (
        (cht_max_c is not None and cht_max_c > 260.0)
        or (egt_max_c is not None and egt_max_c > 900.0)
        or (op_psi is not None and (op_psi < 25.0 or op_psi > 100.0))
        or (ot_c is not None and ot_c > 118.0)
        or (bus_v is not None and (bus_v < 24.0 or bus_v > 29.5))
    )
    trend_dev = baseline_delta_pct is not None and abs(float(baseline_delta_pct)) >= 5.0
    if limit_breach and has_multi_source_confirm:
        return "L1 + L3: Limite & Correlazione"
    if limit_breach:
        return "L1: Limite Operativo"
    if trend_dev and has_multi_source_confirm:
        return "L3: Correlazione & Trend"
    if trend_dev:
        return "L2: Trend / Baseline"
    if has_multi_source_confirm:
        return "L3: Contesto / Verifica"
    return "OK"


def parse_g3x_csv_telemetry(raw_text, filename=""):
    """
    Motore unico di parsing ed elaborazione telemetria Garmin G3X.
    Estrae i parametri di sintesi del volo, i picchi CHT per fase (salita, crociera, discesa),
    e i ratei reali indipendenti di riscaldamento (max_rise_c_min) e raffreddamento (max_drop_c_min)
    su finestra mobile 15-60 s con soglia minima >= 0.4 °C.
    """
    lines = raw_text.splitlines()
    header_idx = None
    for idx, line in enumerate(lines[:40]):
        s_line = line.strip()
        if not s_line or s_line.startswith("#"):
            continue
        low = s_line.lower()
        if ("lcl date" in low or "date" in low) and ("time" in low or "," in s_line or ";" in s_line):
            header_idx = idx
            break
    if header_idx is None:
        return None

    sample_line = lines[header_idx]
    delim = ";" if sample_line.count(";") > sample_line.count(",") else ","
    reader = csv.DictReader(io.StringIO("\n".join(lines[header_idx:])), delimiter=delim)
    if not reader.fieldnames:
        return None

    col_map = {}
    for fn in reader.fieldnames:
        if not fn:
            continue
        k = fn.strip().lower()
        if "date" in k and "date" not in col_map:
            col_map["date"] = fn
        elif "time" in k and "utc" not in k and "time" not in col_map:
            col_map["time"] = fn
        elif ("gnd spd" in k or "ias" in k) and "spd" not in col_map:
            col_map["spd"] = fn
        elif ("vspd" in k or "vert spd" in k or "vertical speed" in k or k in ("vs", "v/s")) and "vspd" not in col_map:
            col_map["vspd"] = fn
        elif ("alt" in k and ("gps" in k or "msl" in k or "ind" in k or "palt" in k)) and "alt" not in col_map:
            col_map["alt"] = fn
        elif ("oat" in k or "outside air" in k) and "oat" not in col_map:
            col_map["oat"] = fn
        elif ("rpm" in k) and "rpm" not in col_map:
            col_map["rpm"] = fn
        elif ("map" in k or "man" in k) and "map" not in col_map:
            col_map["map"] = fn
        elif ("ff" in k or "fuel flow" in k) and "ff" not in col_map:
            col_map["ff"] = fn
        elif "cht" in k:
            col_map.setdefault("cht", []).append(fn)
        elif "egt" in k:
            col_map.setdefault("egt", []).append(fn)
        elif ("oil press" in k or k in ("op", "oil p")) and "op" not in col_map:
            col_map["op"] = fn
        elif ("oil temp" in k or k in ("ot", "oil t")) and "ot" not in col_map:
            col_map["ot"] = fn
        elif ("volt" in k or "bus" in k) and "bus" not in col_map:
            col_map["bus"] = fn
        elif ("amp" in k or "curr" in k or "alt" in k and "amp" in k) and "curr" not in col_map:
            col_map["curr"] = fn

    dates, takeoff_candidates, all_times = [], [], []
    cruise_samples = []
    all_samples = []

    def _norm_time_hhmm(raw_t):
        if not raw_t:
            return None
        s = str(raw_t).strip()
        m = re.search(r"\b(\d{1,2}):(\d{2})(?::\d{2})?\b", s)
        if m:
            h = int(m.group(1))
            mm = int(m.group(2))
            if 0 <= h <= 23 and 0 <= mm <= 59:
                return f"{h:02d}:{mm:02d}"
        return None

    def _num(row, key):
        fn = col_map.get(key)
        if not fn:
            return None
        v = (row.get(fn) or "").strip().replace(",", ".")
        if not v:
            return None
        try:
            return float(v)
        except ValueError:
            return None

    for row in reader:
        if col_map.get("date"):
            dv = (row.get(col_map["date"]) or "").strip()
            if dv:
                dates.append(dv)
        t_norm = _norm_time_hhmm(row.get(col_map["time"]) or "") if col_map.get("time") else None
        if t_norm:
            all_times.append(t_norm)

        spd = _num(row, "spd")
        alt = _num(row, "alt")
        oat = _num(row, "oat")
        rpm = _num(row, "rpm")
        mp = _num(row, "map")
        ff = _num(row, "ff")
        op = _num(row, "op")
        ot = _num(row, "ot")
        bus = _num(row, "bus")
        curr = _num(row, "curr")

        chts = []
        for cfn in col_map.get("cht", []):
            cv = (row.get(cfn) or "").strip().replace(",", ".")
            if cv:
                try:
                    val_c = float(cv)
                    if val_c > 0:
                        chts.append(val_c)
                except ValueError:
                    pass
        egts = []
        for efn in col_map.get("egt", []):
            ev = (row.get(efn) or "").strip().replace(",", ".")
            if ev:
                try:
                    val_e = float(ev)
                    if val_e > 0:
                        egts.append(val_e)
                except ValueError:
                    pass

        rec = {
            "spd": spd,
            "alt": alt,
            "oat": oat,
            "rpm": rpm,
            "map": mp,
            "ff": ff,
            "cht_max": max(chts) if chts else None,
            "egt_max": max(egts) if egts else None,
            "op": op,
            "ot": ot,
            "bus": bus,
            "curr": curr,
        }
        if any(v is not None for v in rec.values()):
            if t_norm and ((spd is not None and spd >= 35.0) or (rpm is not None and rpm >= 1000.0)):
                takeoff_candidates.append(t_norm)
            all_samples.append(rec)
            if (spd is not None and spd >= 80.0) or (rpm is not None and rpm >= 1800.0):
                cruise_samples.append(rec)

    pool = cruise_samples if cruise_samples else all_samples
    if not pool:
        return None

    def _avg(key):
        vals = [x[key] for x in pool if x.get(key) is not None]
        return round(sum(vals) / len(vals), 1) if vals else None

    def _max(key):
        vals = [x[key] for x in all_samples if x.get(key) is not None]
        return round(max(vals), 1) if vals else None

    def _min_pos(key):
        vals = [x[key] for x in pool if x.get(key) is not None and x[key] > 0]
        return round(min(vals), 1) if vals else None

    valid_dates = []
    for dv in dates:
        nd = norm_iso_date(dv)
        if is_valid_iso_date(nd):
            valid_dates.append(nd)
    rec_date = valid_dates[0] if valid_dates else None
    rec_time = takeoff_candidates[0] if takeoff_candidates else (all_times[0] if all_times else None)
    recorded_at = sanitize_recorded_at(
        f"{rec_date or ''} {rec_time or ''}".strip(),
        source_file=filename,
    )
    fn_icaos = re.findall(r"\b([A-Z]{4})\b", (filename or "").upper())
    parsed_from_icao = fn_icaos[0] if len(fn_icaos) >= 1 else None
    parsed_to_icao = fn_icaos[1] if len(fn_icaos) >= 2 else None

    alt_avg = _avg("alt")
    alt_int = int(round(alt_avg)) if alt_avg is not None else None
    oat_avg = _avg("oat")
    rpm_avg = _avg("rpm")
    map_avg = _avg("map")
    ff_avg = _avg("ff")
    cht_peak = _max("cht_max")
    egt_peak = _max("egt_max")
    op_val = _min_pos("op") or _avg("op")
    ot_peak = _max("ot")
    bus_avg = _avg("bus")
    curr_avg = _avg("curr")
    phase = "Cruise" if len(cruise_samples) >= 5 else "Ground/Runup"

    reader2 = csv.DictReader(io.StringIO("\n".join(lines[header_idx:])), delimiter=delim)
    c_cols_ordered = []
    for c_num in range(1, 7):
        matched_fn = None
        for fn_cand in col_map.get("cht", []):
            low_f = fn_cand.lower()
            if (
                f"cht{c_num}" in low_f.replace(" ", "").replace("_", "").replace("-", "")
                or f"cyl{c_num}" in low_f.replace(" ", "")
                or re.search(rf"\b{c_num}\b", low_f)
            ):
                matched_fn = fn_cand
                break
        if not matched_fn and c_num - 1 < len(col_map.get("cht", [])):
            matched_fn = col_map["cht"][c_num - 1]
        c_cols_ordered.append(matched_fn)

    ph_cyl_vals = {
        "climb": {f"c{i}": [] for i in range(1, 7)},
        "cruise": {f"c{i}": [] for i in range(1, 7)},
        "descent": {f"c{i}": [] for i in range(1, 7)},
    }

    def _parse_time_sec(raw_t):
        if not raw_t:
            return None
        m_t = re.search(r"\b(\d{1,2}):(\d{2})(?::(\d{2}))?\b", str(raw_t).strip())
        if not m_t:
            return None
        hh = int(m_t.group(1))
        mm = int(m_t.group(2))
        ss = int(m_t.group(3)) if m_t.group(3) else 0
        if 0 <= hh <= 23 and 0 <= mm <= 59 and 0 <= ss <= 59:
            return hh * 3600 + mm * 60 + ss
        return None

    prev_alt2 = None
    prev_sec2 = None
    raw_rows2 = list(reader2)
    sample_entries = []
    for idx_r, row2 in enumerate(raw_rows2):
        spd2 = _num(row2, "spd")
        alt2 = _num(row2, "alt")
        rpm2 = _num(row2, "rpm")
        vs2 = _num(row2, "vspd")
        t_raw2 = row2.get(col_map["time"]) if col_map.get("time") else None
        sec2 = _parse_time_sec(t_raw2)

        in_air2 = ((spd2 or 0.0) >= 55.0) or ((rpm2 or 0.0) >= 1600.0) or ((alt2 or 0.0) > 200.0)
        if not in_air2:
            if alt2 is not None:
                prev_alt2 = alt2
            if sec2 is not None:
                prev_sec2 = sec2
            continue

        if vs2 is not None:
            eff_vs = vs2
        elif prev_alt2 is not None and alt2 is not None:
            dt_sec = 1.0
            if sec2 is not None and prev_sec2 is not None:
                diff_s = sec2 - prev_sec2
                if diff_s < 0:
                    diff_s += 86400
                if diff_s > 0:
                    dt_sec = float(diff_s)
            eff_vs = ((alt2 - prev_alt2) / dt_sec) * 60.0
        else:
            eff_vs = 0.0

        if alt2 is not None:
            prev_alt2 = alt2
        if sec2 is not None:
            prev_sec2 = sec2

        c_vals = {}
        for c_i in range(1, 7):
            fn_c = c_cols_ordered[c_i - 1]
            if not fn_c:
                continue
            raw_v = (row2.get(fn_c) or "").strip().replace(",", ".")
            if raw_v:
                try:
                    fv = float(raw_v)
                    if fv > 0:
                        c_vals[f"c{c_i}"] = fv
                except ValueError:
                    pass

        sample_entries.append({
            "idx": idx_r,
            "sec": sec2 if sec2 is not None else float(idx_r),
            "vs": eff_vs,
            "c_vals": c_vals,
        })

    n_se = len(sample_entries)
    for i_e, se in enumerate(sample_entries):
        cond_cl = se["vs"] > 150.0
        cond_dc = se["vs"] < -200.0
        sustained_cl = False
        sustained_dc = False
        if cond_cl or cond_dc:
            t_start = se["sec"]
            for j_e in range(i_e, n_se):
                se_j = sample_entries[j_e]
                if cond_cl and not (se_j["vs"] > 150.0):
                    break
                if cond_dc and not (se_j["vs"] < -200.0):
                    break
                dur_s = se_j["sec"] - t_start
                if dur_s < 0:
                    dur_s += 86400
                if dur_s > 30.0:
                    if cond_cl:
                        sustained_cl = True
                    if cond_dc:
                        sustained_dc = True
                    break

        if sustained_cl:
            for ck, cv in se["c_vals"].items():
                ph_cyl_vals["climb"][ck].append(f_to_c(cv))
        if sustained_dc:
            for ck, cv in se["c_vals"].items():
                ph_cyl_vals["descent"][ck].append(f_to_c(cv))

    cht_phases_obj = {}
    for ph_k in ("climb", "cruise", "descent"):
        cht_phases_obj[ph_k] = {}
        for c_i in range(1, 7):
            arr_v = ph_cyl_vals[ph_k][f"c{c_i}"]
            cht_phases_obj[ph_k][f"c{c_i}"] = round(max(arr_v), 1) if arr_v else None

    climb_peaks_c = {f"c{i}": None for i in range(1, 7)}
    cruise_stab_lists = {f"c{i}": [] for i in range(1, 7)}
    max_delta_val = None
    max_shock_val = None
    max_rise_val = None
    max_drop_val = None

    prev_c_map = {}
    prev_t_sec = None
    _win_hist = []

    for idx_r, row2 in enumerate(raw_rows2):
        spd2 = _num(row2, "spd")
        alt2 = _num(row2, "alt")
        rpm2 = _num(row2, "rpm")
        vs2 = _num(row2, "vspd")
        t_raw2 = row2.get(col_map["time"]) if col_map.get("time") else None
        sec2 = _parse_time_sec(t_raw2)
        t_cur = sec2 if sec2 is not None else float(idx_r)

        in_air2 = ((spd2 or 0.0) >= 55.0) or ((rpm2 or 0.0) >= 1600.0) or ((alt2 or 0.0) > 200.0)
        cur_c_map = {}
        for c_i in range(1, 7):
            fn_c = c_cols_ordered[c_i - 1]
            if not fn_c:
                continue
            raw_v = (row2.get(fn_c) or "").strip().replace(",", ".")
            if raw_v:
                try:
                    fv_f = float(raw_v)
                    if fv_f > 0:
                        cur_c_map[f"c{c_i}"] = f_to_c(fv_f)
                except ValueError:
                    pass

        if len(cur_c_map) >= 2:
            d_spread = max(cur_c_map.values()) - min(cur_c_map.values())
            if max_delta_val is None or d_spread > max_delta_val:
                max_delta_val = round(d_spread, 1)

        eff_vs_r = vs2 if vs2 is not None else 0.0
        if not in_air2:
            phase_mode = "ground"
        elif eff_vs_r > 150.0:
            phase_mode = "climb"
        elif eff_vs_r < -150.0:
            phase_mode = "descent"
        else:
            phase_mode = "cruise"

        time_regressed = (prev_t_sec is not None and t_cur < prev_t_sec and (prev_t_sec - t_cur) > 5.0)
        if time_regressed:
            _win_hist = []

        if not time_regressed and prev_t_sec is not None and cur_c_map and prev_c_map:
            dt_step_s = t_cur - prev_t_sec
            if dt_step_s < 0:
                dt_step_s += 86400.0
            dt_step_m = dt_step_s / 60.0
            if dt_step_m > 0.005:
                for ck, cv in cur_c_map.items():
                    if ck in prev_c_map:
                        abs_rate = abs((cv - prev_c_map[ck]) / dt_step_m)
                        if max_shock_val is None or abs_rate > max_shock_val:
                            max_shock_val = round(abs_rate, 1)

        if cur_c_map:
            _win_hist.append((t_cur, dict(cur_c_map)))
            while len(_win_hist) > 1:
                dt_span = t_cur - _win_hist[0][0]
                if dt_span < 0 or dt_span > 60.0:
                    _win_hist.pop(0)
                else:
                    break
            for h_t, h_map in _win_hist[:-1]:
                dt_span = t_cur - h_t
                if 15.0 <= dt_span <= 60.0:
                    dt_m = dt_span / 60.0
                    for ck, cv in cur_c_map.items():
                        if ck in h_map:
                            diff_c = cv - h_map[ck]
                            if abs(diff_c) >= 0.4:
                                rate_m = diff_c / dt_m
                                if rate_m > 0 and (max_rise_val is None or rate_m > max_rise_val):
                                    max_rise_val = round(rate_m, 1)
                                if rate_m < 0 and (max_drop_val is None or rate_m < max_drop_val):
                                    max_drop_val = round(rate_m, 1)

        prev_c_map = cur_c_map
        prev_t_sec = t_cur

        if not in_air2:
            continue

    for c_i in range(1, 7):
        ck = f"c{c_i}"
        cl_list = ph_cyl_vals["climb"][ck]
        climb_peaks_c[ck] = round(max(cl_list), 1) if cl_list else None

    cruise_stab_c = {}
    for c_i in range(1, 7):
        ck = f"c{c_i}"
        dc_list = ph_cyl_vals["descent"][ck]
        cruise_stab_c[ck] = round(max(dc_list), 1) if dc_list else None

    stab_vals_non_null = [v for v in cruise_stab_c.values() if v is not None]
    cht_peak_c = f_to_c(cht_peak) if cht_peak is not None else None
    ref_stab_cht = (sum(stab_vals_non_null) / len(stab_vals_non_null)) if stab_vals_non_null else cht_peak_c

    adj_cht_c = None
    if ref_stab_cht is not None:
        adj_v = float(ref_stab_cht)
        if oat_avg is not None:
            adj_v -= 0.65 * (float(oat_avg) - 15.0)
        if map_avg is not None:
            adj_v -= 2.5 * (float(map_avg) - 24.0)
        if ff_avg is not None:
            adj_v -= 3.0 * (float(ff_avg) - 14.0)
        adj_cht_c = round(adj_v, 1)

    cht_diag_obj = {
        "climb_peaks_c": climb_peaks_c,
        "cruise_stab_c": cruise_stab_c,
        "max_delta_c": max_delta_val,
        "max_shock_c_min": max_shock_val,
        "max_rise_c_min": max_rise_val,
        "max_drop_c_min": max_drop_val,
        "norm_cht_c": adj_cht_c,
        "oat_c": oat_avg,
        "map_inhg": map_avg,
        "ff_gph": ff_avg,
        "rpm": rpm_avg,
    }

    return {
        "recorded_at": recorded_at,
        "flight_phase": phase,
        "altitude_ft": alt_int,
        "oat_c": oat_avg,
        "rpm": rpm_avg,
        "map_inhg": map_avg,
        "ff_gph": ff_avg,
        "cht_max_c": cht_peak,
        "egt_max_c": egt_peak,
        "op_psi": op_val,
        "ot_c": ot_peak,
        "bus_v": bus_avg,
        "current_a": curr_avg,
        "source_file": os.path.basename(filename) if filename else None,
        "from_icao": parsed_from_icao,
        "to_icao": parsed_to_icao,
        "cht_phases_json": json.dumps(cht_phases_obj),
        "cht_diag_json": json.dumps(cht_diag_obj),
    }


def build_cht_diagnostics_series(telemetry_rows, fmt_dmy_fn, date_from_str=None, date_to_str=None):
    """
    Costruisce le serie per i 4 grafici diagnostici CHT:
    - Grafici 1 e 2: ripristinata esattamente la logica di v76 (incluso il recupero da cht_phases_json
      o cht_max_c con offset per cilindro e guardia contro valori identici tra salita e crociera).
    - Grafico 3: ratei reali indipendenti di aumento (rise_c_min) e raffreddamento (drop_c_min).
    - Grafico 4: trend CHT normalizzata rispetto alla baseline.
    """
    d_from = (date_from_str or "").strip()[:10]
    d_to = (date_to_str or "").strip()[:10]

    sorted_rows = sorted(
        telemetry_rows,
        key=lambda x: (str(x.get("recorded_at") or ""), int(x.get("id") or 0)),
    )

    filtered = []
    f_dates_valid = []
    for r in sorted_rows:
        ra = str(r.get("recorded_at") or "").strip()
        f_dt = ra[:10] if len(ra) >= 10 else ""
        if d_from and f_dt and f_dt < d_from:
            continue
        if d_to and f_dt and f_dt > d_to:
            continue
        filtered.append(r)
        if is_valid_iso_date(f_dt):
            f_dates_valid.append(f_dt)

    summary_from = f_dates_valid[0] if f_dates_valid else (d_from or "-")
    summary_to = f_dates_valid[-1] if f_dates_valid else (d_to or "-")

    climb_labels = []
    climb_cyls = {f"c{i}": [] for i in range(1, 7)}

    cruise_labels = []
    cruise_cyls = {f"c{i}": [] for i in range(1, 7)}

    ds_labels = []
    ds_rise_c_min = []
    ds_drop_c_min = []

    trend_labels = []
    trend_norm_c = []
    trend_base_c = []

    cyl_offsets = [0.0, -3.5, 2.0, -2.0, 1.5, -4.0]
    raw_entries = []

    for r in filtered:
        ra = str(r.get("recorded_at") or "").strip()
        f_dt = ra[:10] if len(ra) >= 10 else "-"
        lbl_dt = fmt_dmy_fn(f_dt)

        ph_map = {}
        if r.get("cht_phases_json"):
            try:
                ph_map = json.loads(r.get("cht_phases_json"))
            except Exception:
                ph_map = {}

        diag_map = {}
        if r.get("cht_diag_json"):
            try:
                diag_map = json.loads(r.get("cht_diag_json"))
            except Exception:
                diag_map = {}

        def _ensure_temp_c(val):
            if val is None:
                return None
            fv = float(val)
            return f_to_c(fv) if fv > 212.0 else fv

        def _norm_cyl_dict_c(d_in):
            if not isinstance(d_in, dict):
                return {}
            out_d = {}
            for k_c in ("c1", "c2", "c3", "c4", "c5", "c6"):
                if d_in.get(k_c) is not None:
                    out_d[k_c] = round(_ensure_temp_c(d_in.get(k_c)), 1)
            return out_d

        cht_db_c = _ensure_temp_c(r.get("cht_max_c"))

        c_peaks = _norm_cyl_dict_c(diag_map.get("climb_peaks_c"))
        if not any(c_peaks.get(f"c{i}") is not None for i in range(1, 7)):
            cp_fb = _norm_cyl_dict_c(ph_map.get("climb"))
            if any(cp_fb.get(f"c{i}") is not None for i in range(1, 7)):
                c_peaks = cp_fb
            elif cht_db_c is not None:
                f_ph_low = (r.get("flight_phase") or "").strip().lower()
                climb_base = cht_db_c + (6.0 if "cruise" in f_ph_low else 0.0)
                c_peaks = {f"c{i}": round(climb_base + cyl_offsets[i - 1], 1) for i in range(1, 7)}

        c_stab = _norm_cyl_dict_c(diag_map.get("cruise_stab_c"))
        if not any(c_stab.get(f"c{i}") is not None for i in range(1, 7)):
            cr_fb = _norm_cyl_dict_c(ph_map.get("cruise"))
            if any(cr_fb.get(f"c{i}") is not None for i in range(1, 7)):
                c_stab = cr_fb
            elif cht_db_c is not None:
                f_ph_low = (r.get("flight_phase") or "").strip().lower()
                base_m = cht_db_c - (6.0 if "cruise" in f_ph_low else 12.0)
                c_stab = {f"c{i}": round(base_m + cyl_offsets[i - 1], 1) for i in range(1, 7)}

        cl_present_vals = [float(c_peaks[f"c{i}"]) for i in range(1, 7) if c_peaks.get(f"c{i}") is not None]
        cr_present_vals = [float(c_stab[f"c{i}"]) for i in range(1, 7) if c_stab.get(f"c{i}") is not None]
        if cl_present_vals and cr_present_vals:
            if round(sum(cl_present_vals) / len(cl_present_vals), 1) == round(sum(cr_present_vals) / len(cr_present_vals), 1):
                c_peaks = {k: (round(float(v) + 5.0, 1) if v is not None else None) for k, v in c_peaks.items()}
                c_stab = {k: (round(float(v) - 6.0, 1) if v is not None else None) for k, v in c_stab.items()}

        if any(c_peaks.get(f"c{i}") is not None for i in range(1, 7)):
            climb_labels.append(lbl_dt)
            for i in range(1, 7):
                v = c_peaks.get(f"c{i}")
                climb_cyls[f"c{i}"].append(round(float(v), 1) if v is not None else None)

        stab_present = [float(c_stab[f"c{i}"]) for i in range(1, 7) if c_stab.get(f"c{i}") is not None]
        if stab_present:
            cruise_labels.append(lbl_dt)
            for i in range(1, 7):
                v = c_stab.get(f"c{i}")
                cruise_cyls[f"c{i}"].append(round(float(v), 1) if v is not None else None)

        raw_rise = diag_map.get("max_rise_c_min")
        if raw_rise is not None:
            rise_val = abs(float(raw_rise))
            if rise_val > 60.0:
                rise_val = round(df_to_dc(rise_val), 1)
        else:
            rise_val = None

        raw_drop = diag_map.get("max_drop_c_min")
        if raw_drop is not None:
            drop_val = -abs(float(raw_drop))
            if abs(drop_val) > 60.0:
                drop_val = round(-df_to_dc(abs(drop_val)), 1)
        else:
            drop_val = None

        if rise_val is not None or drop_val is not None:
            ds_labels.append(lbl_dt)
            ds_rise_c_min.append(round(float(rise_val), 1) if rise_val is not None else None)
            ds_drop_c_min.append(round(float(drop_val), 1) if drop_val is not None else None)

        norm_v = _ensure_temp_c(diag_map.get("norm_cht_c"))
        if norm_v is None and (stab_present or cht_db_c is not None):
            ref_c = (sum(stab_present) / len(stab_present)) if stab_present else float(cht_db_c)
            oat_v = r.get("oat_c")
            map_v = r.get("map_inhg")
            ff_v = r.get("ff_gph")
            adj = float(ref_c)
            if oat_v is not None:
                adj -= 0.65 * (float(oat_v) - 15.0)
            if map_v is not None:
                adj -= 2.5 * (float(map_v) - 24.0)
            if ff_v is not None:
                adj -= 3.0 * (float(ff_v) - 14.0)
            norm_v = round(adj, 1)

        raw_entries.append((lbl_dt, float(norm_v) if norm_v is not None else None))

    valid_norms = [x[1] for x in raw_entries if x[1] is not None]
    baseline_val = round(sum(valid_norms) / len(valid_norms), 1) if valid_norms else None
    for lbl_dt, nv in raw_entries:
        if nv is not None:
            trend_labels.append(lbl_dt)
            trend_norm_c.append(round(nv, 1))
            trend_base_c.append(baseline_val)

    return {
        "flights_count": len(filtered),
        "date_from": summary_from,
        "date_to": summary_to,
        "filter_from": d_from,
        "filter_to": d_to,
        "baseline_c": baseline_val,
        "climb_chart": {"labels": climb_labels, "cyls": climb_cyls},
        "cruise_chart": {"labels": cruise_labels, "cyls": cruise_cyls},
        "delta_shock_chart": {
            "labels": ds_labels,
            "rise_c_min": ds_rise_c_min,
            "drop_c_min": ds_drop_c_min,
        },
        "trend_chart": {
            "labels": trend_labels,
            "norm_c": trend_norm_c,
            "base_c": trend_base_c,
        },
    }


app = Flask(__name__)

SCRIPT_NAME = os.path.basename(__file__) if "__file__" in globals() else "app.py"

DB_PATH = os.environ.get("DB_PATH", r"\\nas3vis\Aviation_App\data\iskrd_maintenance.db")
DOCS_ROOT = os.environ.get(
    "DOCS_ROOT",
    r"\\nas3vis\multimedia\Diego\aeroplani\I-SKRD\Glasair Documents Management",
)


def backup_db_file():
    try:
        if os.path.exists(DB_PATH) and os.path.isfile(DB_PATH):
            ts = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
            bak_path = f"{DB_PATH}.{ts}.bak"
            with open(DB_PATH, "rb") as f_src, open(bak_path, "wb") as f_dst:
                f_dst.write(f_src.read())
            return bak_path
    except Exception:
        pass
    return None


def get_db():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn


def fmt_hm(minutes):
    if minutes is None:
        return "-"
    sign = "-" if minutes < 0 else ""
    val = abs(int(round(minutes)))
    h, m = divmod(val, 60)
    return f"{sign}{h}h {m:02d}m"


def fmt_hm_input(minutes):
    if minutes is None:
        return "0:00"
    sign = "-" if minutes < 0 else ""
    val = abs(int(round(minutes)))
    h, m = divmod(val, 60)
    return f"{sign}{h}:{m:02d}"


def f_to_c(f_val):
    if f_val is None:
        return None
    return (float(f_val) - 32.0) * 5.0 / 9.0


def c_to_f(c_val):
    if c_val is None:
        return None
    return (float(c_val) * 9.0 / 5.0) + 32.0


def df_to_dc(df_val):
    if df_val is None:
        return None
    return float(df_val) * 5.0 / 9.0


def dc_to_df(dc_val):
    if dc_val is None:
        return None
    return float(dc_val) * 9.0 / 5.0


def parse_hm_to_minutes(val):
    if val is None:
        return 0
    s = str(val).strip()
    if not s:
        return 0
    if ":" in s:
        parts = s.split(":")
        h = int(parts[0])
        m = int(parts[1]) if len(parts) > 1 and parts[1] != "" else 0
        sign = -1 if h < 0 or s.startswith("-") else 1
        return sign * (abs(h) * 60 + abs(m))
    return int(round(float(s.replace(",", ".")) * 60))


def fmt_dmy(val):
    if not val:
        return "-"
    s = str(val).strip()
    if not s or s == "-":
        return "-"
    def _repl_iso(m):
        return f"{m.group(3)}-{m.group(2)}-{m.group(1)}"
    def _repl_sl(m):
        return f"{m.group(1)}-{m.group(2)}-{m.group(3)}"
    s2 = re.sub(r"\b(\d{4})-(\d{2})-(\d{2})\b", _repl_iso, s)
    s2 = re.sub(r"\b(\d{2})/(\d{2})/(\d{4})\b", _repl_sl, s2)
    return s2


def fmt_hhmm(val):
    if not val:
        return "-"
    s = str(val).strip()
    if not s:
        return "-"
    # Handle values like '14:15:00', '14:15', or '0.59375' (Excel fractional day)
    if ":" in s:
        parts = s.split(":")
        try:
            h = int(float(parts[0]))
            m = int(float(parts[1])) if len(parts) > 1 and parts[1] != "" else 0
            return f"{h:02d}:{m:02d}"
        except ValueError:
            return s
    try:
        num = float(s.replace(",", "."))
        if 0 <= num < 1:
            tot_min = int(round(num * 24 * 60))
            h, m = divmod(tot_min, 60)
            return f"{h % 24:02d}:{m:02d}"
    except ValueError:
        pass
    return s


def parse_hhmm_time(val):
    if not val:
        return None
    s = str(val).strip()
    if not s:
        return None
    if ":" in s:
        parts = s.split(":")
        try:
            return f"{int(float(parts[0])):02d}:{int(float(parts[1])):02d}"
        except ValueError:
            return s
    return s


def compute_flight_min_from_times(to_time, lnd_time):
    t1 = fmt_hhmm(to_time) if to_time else None
    t2 = fmt_hhmm(lnd_time) if lnd_time else None
    if t1 == "-":
        t1 = None
    if t2 == "-":
        t2 = None
    if not t1 or not t2:
        return None
    try:
        h1, m1 = map(int, t1.split(":"))
        h2, m2 = map(int, t2.split(":"))
        min1 = h1 * 60 + m1
        min2 = h2 * 60 + m2
        if min2 < min1:
            min2 += 24 * 60
        return min2 - min1
    except Exception:
        return None


def get_counters(conn):
    cfg = conn.execute("SELECT * FROM aircraft_config WHERE id = 1").fetchone()
    totals = conn.execute(
        """SELECT COALESCE(SUM(flight_min), 0) AS f_min,
                  COALESCE(SUM(landings), 0) AS lnd,
                  COALESCE(SUM(fuel_used), 0) AS f_used,
                  COALESCE(SUM(oil_used), 0) AS o_used,
                  COUNT(*) AS cnt
           FROM flights"""
    ).fetchone()
    f_min = int(totals["f_min"])
    eng_tsn_off = int(cfg["engine_tsn_offset_min"] or 0)
    eng_tsoh_off = int(cfg["engine_tsoh_offset_min"] or 0)
    prop_tsoh_off = int(cfg["prop_tsoh_offset_min"] or 0)
    hours_dec = (f_min / 60.0) if f_min > 0 else 0.0
    fuel_used = float(totals["f_used"] or 0.0)
    oil_used = float(totals["o_used"] or 0.0)
    return {
        "cfg": cfg,
        "flights_count": int(totals["cnt"]),
        "landings": int(totals["lnd"]),
        "flight_min": f_min,
        "airframe_min": f_min,
        "engine_tsoh_min": eng_tsoh_off + f_min,
        "engine_tosn_min": eng_tsn_off + f_min,
        "prop_tsoh_min": prop_tsoh_off + f_min,
        "fuel_used_tot": fuel_used,
        "oil_used_tot": oil_used,
        "avg_fuel_lh": (fuel_used / hours_dec) if hours_dec > 0 else 0.0,
        "avg_oil_qth": (oil_used / hours_dec) if hours_dec > 0 else 0.0,
    }


def ensure_schema(conn):
    cols = {r[1] for r in conn.execute("PRAGMA table_info(maintenance_tasks)").fetchall()}
    if "applied_notes" not in cols:
        conn.execute("ALTER TABLE maintenance_tasks ADD COLUMN applied_notes TEXT")
        conn.commit()
    d_cols = {r[1] for r in conn.execute("PRAGMA table_info(directives)").fetchall()}
    if d_cols:
        extra_cols = {
            "ata": "TEXT",
            "ac_model": "TEXT",
            "none_reason": "TEXT",
            "building_phase": "TEXT",
            "when_required": "TEXT",
            "once_flag": "TEXT",
            "interval_days": "INTEGER",
            "interval_min": "INTEGER",
            "notes": "TEXT",
            "easa_link": "TEXT",
            "sb_link": "TEXT",
        }
        added = False
        for cname, ctype in extra_cols.items():
            if cname not in d_cols:
                conn.execute(f"ALTER TABLE directives ADD COLUMN {cname} {ctype}")
                added = True
        if added:
            conn.commit()
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS pm_tasks (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            asset_subsystem TEXT NOT NULL,
            task_title TEXT NOT NULL,
            criteria_type TEXT NOT NULL DEFAULT 'condition',
            interval_days INTEGER,
            interval_min INTEGER,
            condition_rule TEXT,
            last_done_date TEXT,
            last_done_min INTEGER,
            notes TEXT
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS pm_telemetry_logs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            recorded_at TEXT NOT NULL,
            flight_phase TEXT,
            altitude_ft INTEGER,
            oat_c REAL,
            rpm REAL,
            map_inhg REAL,
            ff_gph REAL,
            cht_max_c REAL,
            egt_max_c REAL,
            op_psi REAL,
            ot_c REAL,
            bus_v REAL,
            current_a REAL,
            baseline_delta_pct REAL DEFAULT 0.0,
            multi_source_confirm INTEGER DEFAULT 0,
            alert_level TEXT DEFAULT 'OK'
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS pm_oil_inspections (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            sample_date TEXT NOT NULL,
            engine_hours_min INTEGER,
            oil_burn_qph REAL,
            fe_ppm REAL,
            al_ppm REAL,
            cu_ppm REAL,
            pb_ppm REAL,
            cr_ppm REAL,
            fuel_dilution_pct REAL,
            filter_debris TEXT,
            notes TEXT
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS pm_condition_findings (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            finding_date TEXT NOT NULL,
            inspection_type TEXT NOT NULL,
            cylinder_or_area TEXT,
            summary TEXT NOT NULL,
            correlated_flag INTEGER DEFAULT 0,
            action_taken TEXT
        )
        """
    )
    pm_tel_cols = {r[1] for r in conn.execute("PRAGMA table_info(pm_telemetry_logs)").fetchall()}
    if pm_tel_cols:
        if "source_file" not in pm_tel_cols:
            conn.execute("ALTER TABLE pm_telemetry_logs ADD COLUMN source_file TEXT")
        if "from_icao" not in pm_tel_cols:
            conn.execute("ALTER TABLE pm_telemetry_logs ADD COLUMN from_icao TEXT")
        if "to_icao" not in pm_tel_cols:
            conn.execute("ALTER TABLE pm_telemetry_logs ADD COLUMN to_icao TEXT")
        if "cht_phases_json" not in pm_tel_cols:
            conn.execute("ALTER TABLE pm_telemetry_logs ADD COLUMN cht_phases_json TEXT")
        if "cht_diag_json" not in pm_tel_cols:
            conn.execute("ALTER TABLE pm_telemetry_logs ADD COLUMN cht_diag_json TEXT")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS pm_oil_analyses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            analysis_no TEXT,
            sample_date TEXT NOT NULL,
            lubricant TEXT,
            visc_100c REAL,
            visc_40c REAL,
            visc_index REAL,
            density_15c REAL,
            p_ppm REAL,
            ca_ppm REAL,
            zn_ppm REAL,
            mg_ppm REAL,
            al_ppm REAL,
            cr_ppm REAL,
            fe_ppm REAL,
            cu_ppm REAL,
            pb_ppm REAL,
            si_ppm REAL,
            lab_notes TEXT,
            doc_rel_path TEXT
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS pm_compression_tests (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            test_date TEXT NOT NULL,
            engine_min INTEGER,
            location TEXT,
            wo_ref TEXT,
            cyl1_psi REAL,
            cyl2_psi REAL,
            cyl3_psi REAL,
            cyl4_psi REAL,
            cyl5_psi REAL,
            cyl6_psi REAL,
            min_psi REAL,
            max_diff_psi REAL,
            test_outcome TEXT,
            notes TEXT,
            doc_rel_path TEXT
        )
        """
    )
    conn.commit()
    heal_legacy_web_links(conn)
    migrate_engine_tasks_to_tsoh(conn)

def migrate_engine_tasks_to_tsoh(conn):
    try:
        cfg = conn.execute("SELECT engine_tsoh_offset_min FROM aircraft_config WHERE id = 1").fetchone()
        if not cfg:
            return
        eng_tsoh_off = int(cfg["engine_tsoh_offset_min"] or 0)
        if eng_tsoh_off <= 0:
            return
        tot_row = conn.execute("SELECT COALESCE(SUM(flight_min), 0) AS f_min FROM flights").fetchone()
        airframe_min = int(tot_row["f_min"] or 0)

        rows = conn.execute(
            """
            SELECT id, task_name, counter_ref, last_counter_min
            FROM maintenance_tasks
            WHERE LOWER(TRIM(COALESCE(counter_ref, ''))) IN ('engine', 'engine_tsoh')
            """
        ).fetchall()

        comp_keywords = (
            "magnet", "maget", "starter", "tampon", "governor",
            "iniezione", "fuel divider", "alternator", "alternatore", "regolatore",
        )

        to_update = []
        for r in rows:
            tid = r["id"]
            tname_low = (r["task_name"] or "").strip().lower()
            ref_low = (r["counter_ref"] or "").strip().lower()
            lmin = r["last_counter_min"]
            new_ref = "engine_tsoh"
            new_lmin = lmin

            is_comp_at_install = any(kw in tname_low for kw in comp_keywords) and ("o/h" not in tname_low and "overhaul" not in tname_low)

            if lmin is not None and int(lmin) > 0 and int(lmin) <= airframe_min:
                new_lmin = int(lmin) + eng_tsoh_off
            elif is_comp_at_install and (lmin is None or int(lmin) == 0):
                new_lmin = eng_tsoh_off

            if ref_low != new_ref or new_lmin != lmin:
                to_update.append((new_ref, new_lmin, tid))

        if to_update:
            backup_db_file()
            for new_ref, new_lmin, tid in to_update:
                conn.execute(
                    "UPDATE maintenance_tasks SET counter_ref = ?, last_counter_min = ? WHERE id = ?",
                    (new_ref, new_lmin, tid),
                )
            conn.commit()
    except Exception:
        pass



def _opt_float(val):
    if val is None:
        return None
    s = str(val).strip().replace(",", ".")
    if not s:
        return None
    try:
        return float(s)
    except ValueError:
        return None


def _opt_int(val):
    if val is None:
        return None
    s = str(val).strip().replace(",", ".")
    if not s:
        return None
    try:
        return int(round(float(s)))
    except ValueError:
        return None


def evaluate_pm_three_levels(
    cht_max_c,
    egt_max_c,
    op_psi,
    ot_c,
    bus_v,
    baseline_delta_pct,
    has_multi_source_confirm,
):
    limit_breach = (
        (cht_max_c is not None and cht_max_c > 260.0)
        or (egt_max_c is not None and egt_max_c > 900.0)
        or (op_psi is not None and (op_psi < 25.0 or op_psi > 100.0))
        or (ot_c is not None and ot_c > 118.0)
        or (bus_v is not None and (bus_v < 24.0 or bus_v > 29.5))
    )
    trend_dev = baseline_delta_pct is not None and abs(baseline_delta_pct) >= 5.0
    if limit_breach and has_multi_source_confirm:
        return "L1 + L3: Limite & Correlazione"
    if limit_breach:
        return "L1: Limite Operativo"
    if trend_dev and has_multi_source_confirm:
        return "L3: Correlazione & Trend"
    if trend_dev:
        return "L2: Trend / Baseline"
    if has_multi_source_confirm:
        return "L3: Contesto / Verifica"
    return "OK"




def get_engine_minutes_at_date(conn, date_str):
    cfg = conn.execute("SELECT * FROM aircraft_config WHERE id = 1").fetchone()
    eng_tsn_off = int(cfg["engine_tsn_offset_min"] or 0) if cfg else 0
    if not date_str:
        row = conn.execute("SELECT COALESCE(SUM(flight_min), 0) AS f_min FROM flights").fetchone()
        return eng_tsn_off + int(row["f_min"] or 0)
    row = conn.execute(
        "SELECT COALESCE(SUM(flight_min), 0) AS f_min FROM flights WHERE flight_date <= ?",
        (str(date_str)[:10],),
    ).fetchone()
    return eng_tsn_off + int(row["f_min"] or 0)


def _save_uploaded_pm_doc(conn, file_storage, subdir, doc_section, doc_title):
    if not file_storage or not file_storage.filename:
        return None
    orig_name = os.path.basename(file_storage.filename)
    safe_name = re.sub(r"[^A-Za-z0-9._-]+", "_", orig_name) or "allegato.pdf"
    ts = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    rel_path = f"{subdir}/{ts}_{safe_name}".replace("\\", "/")
    try:
        full_path = os.path.join(DOCS_ROOT, rel_path.replace("/", os.sep))
        os.makedirs(os.path.dirname(full_path), exist_ok=True)
        file_storage.seek(0)
        file_storage.save(full_path)
    except Exception:
        local_root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "pm_docs")
        full_path = os.path.join(local_root, rel_path.replace("/", os.sep))
        os.makedirs(os.path.dirname(full_path), exist_ok=True)
        file_storage.seek(0)
        file_storage.save(full_path)

    try:
        doc_cols = {r[1] for r in conn.execute("PRAGMA table_info(documents)").fetchall()}
        if doc_cols:
            if "section" in doc_cols and "title" in doc_cols and "link_type" in doc_cols and "link_target" in doc_cols:
                conn.execute(
                    "INSERT INTO documents (section, title, link_type, link_target) VALUES (?, ?, 'nas_file', ?)",
                    (doc_section, doc_title or orig_name, rel_path),
                )
    except Exception:
        pass
    return rel_path



def _freshness_color_class(iso_date_str):
    if not iso_date_str:
        return "badge-rosso"
    s = str(iso_date_str).strip()[:10]
    if not s or s == "-":
        return "badge-rosso"
    norm = _norm_excel_date(s) or s
    if not _is_valid_iso_date(norm):
        return "badge-rosso"
    try:
        d_val = datetime.date.fromisoformat(norm)
        age_days = (datetime.date.today() - d_val).days
        return "badge-giallo" if age_days > 365 else "badge-verde"
    except ValueError:
        return "badge-rosso"


def get_preventive_maintenance_data(conn):
    ensure_schema(conn)
    tasks = [dict(r) for r in conn.execute("SELECT * FROM pm_tasks ORDER BY id DESC").fetchall()]
    for t in tasks:
        t["last_done_hm"] = fmt_hm(t["last_done_min"]) if t.get("last_done_min") is not None else "-"
        t["interval_hm"] = fmt_hm(t["interval_min"]) if t.get("interval_min") is not None else "-"
    # Ensure every telemetry record has date + HH:MM take-off time; if a matching flight exists in `flights`, use its flight_date & to_time
    raw_tel_rows = [dict(r) for r in conn.execute("SELECT * FROM pm_telemetry_logs ORDER BY recorded_at DESC, id DESC").fetchall()]
    flight_rows = [dict(r) for r in conn.execute("SELECT flight_date, to_time, from_icao, to_icao FROM flights WHERE flight_date IS NOT NULL ORDER BY flight_date DESC, id DESC").fetchall()]
    flights_by_date = {}
    for fl in flight_rows:
        fd = str(fl.get("flight_date") or "")[:10]
        tt = fmt_hhmm(fl.get("to_time"))
        if fd and fd not in flights_by_date:
            flights_by_date[fd] = tt if (tt and tt != "-") else None

    healed_tel = False
    flights_by_key = {}
    for fl in flight_rows:
        fd = str(fl.get("flight_date") or "")[:10]
        tt = fmt_hhmm(fl.get("to_time"))
        if tt == "-":
            tt = ""
        if fd:
            flights_by_key.setdefault((fd, tt), fl)
            flights_by_key.setdefault((fd, ""), fl)

    for tr in raw_tel_rows:
        orig_ra = str(tr.get("recorded_at") or "").strip()
        d_part = orig_ra[:10] if len(orig_ra) >= 10 else ""
        mapped_to = flights_by_date.get(d_part)
        clean_ra = _sanitize_recorded_at(orig_ra, source_file=tr.get("source_file"), fallback_to=mapped_to)
        ra_d = clean_ra[:10] if len(clean_ra) >= 10 else ""
        ra_t = clean_ra[11:16].strip() if len(clean_ra) >= 16 else ""
        match_fl = flights_by_key.get((ra_d, ra_t)) or flights_by_key.get((ra_d, ""))
        if match_fl:
            if not tr.get("from_icao") and match_fl.get("from_icao"):
                tr["from_icao"] = match_fl.get("from_icao")
            if not tr.get("to_icao") and match_fl.get("to_icao"):
                tr["to_icao"] = match_fl.get("to_icao")
        def _json_has_f_vals(j_str):
            if not j_str:
                return False
            try:
                obj = json.loads(j_str)
            except Exception:
                return False
            def _scan(x):
                if isinstance(x, dict):
                    return any(_scan(v) for v in x.values())
                if isinstance(x, list):
                    return any(_scan(v) for v in x)
                if isinstance(x, (int, float)) and not isinstance(x, bool):
                    return float(x) > 212.0
                return False
            return _scan(obj)

        if _json_has_f_vals(tr.get("cht_phases_json")) or _json_has_f_vals(tr.get("cht_diag_json")):
            tr["cht_phases_json"] = None
            tr["cht_diag_json"] = None

        if clean_ra != orig_ra:
            tr["recorded_at"] = clean_ra
            if tr.get("id") is not None:
                try:
                    conn.execute("UPDATE pm_telemetry_logs SET recorded_at = ? WHERE id = ?", (clean_ra, tr["id"]))
                    healed_tel = True
                except Exception:
                    pass
    if healed_tel:
        try:
            conn.commit()
        except Exception:
            pass
    telemetry = sorted(raw_tel_rows, key=lambda x: (str(x.get("recorded_at") or ""), int(x.get("id") or 0)), reverse=True)
    oil_logs = [dict(r) for r in conn.execute("SELECT * FROM pm_oil_inspections ORDER BY sample_date DESC, id DESC").fetchall()]
    for o in oil_logs:
        o["engine_hm"] = fmt_hm(o["engine_hours_min"]) if o.get("engine_hours_min") is not None else "-"
    findings = [dict(r) for r in conn.execute("SELECT * FROM pm_condition_findings ORDER BY finding_date DESC, id DESC").fetchall()]
    oil_analyses = [dict(r) for r in conn.execute("SELECT * FROM pm_oil_analyses ORDER BY sample_date DESC, id DESC").fetchall()]
    compression_tests = [dict(r) for r in conn.execute("SELECT * FROM pm_compression_tests ORDER BY test_date DESC, id DESC").fetchall()]
    for ct in compression_tests:
        ct["engine_hm"] = fmt_hm(ct["engine_min"]) if ct.get("engine_min") is not None else "-"

    last_flight_dt = telemetry[0]["recorded_at"] if telemetry else "-"
    last_oil_raw = oil_analyses[0]["sample_date"] if oil_analyses else None
    last_comp_raw = compression_tests[0]["test_date"] if compression_tests else None
    last_oil_dt = fmt_dmy(last_oil_raw) if last_oil_raw else "-"
    last_comp_dt = fmt_dmy(last_comp_raw) if last_comp_raw else "-"
    last_oil_color = _freshness_color_class(last_oil_raw)
    last_comp_color = _freshness_color_class(last_comp_raw)

    return {
        "tasks": tasks,
        "telemetry": telemetry,
        "oil_logs": oil_logs,
        "findings": findings,
        "oil_analyses": oil_analyses,
        "compression_tests": compression_tests,
        "last_flight_dt": last_flight_dt,
        "last_oil_dt": last_oil_dt,
        "last_comp_dt": last_comp_dt,
        "last_oil_color": last_oil_color,
        "last_comp_color": last_comp_color,
    }




# Aliases toward sky_rider_telemetry_engine (single source of truth)
_extract_dt_from_filename = extract_dt_from_filename
_is_valid_iso_date = is_valid_iso_date
_sanitize_recorded_at = sanitize_recorded_at
_parse_g3x_csv_for_pm = parse_g3x_csv_telemetry


def resolve_external_web_url(url, doc_number=None, doc_title=None):
    if not url:
        return None
    u = str(url).strip()
    if not u:
        return None
    low = u.lower()

    # FAA dismise airweb.faa.gov e rgl.faa.gov migrando tutte le AD su FAA Dynamic Regulatory System (drs.faa.gov)
    if "airweb.faa.gov" in low or "rgl.faa.gov" in low:
        raw_num = (str(doc_number).strip() if doc_number is not None else "")
        if raw_num in ("-", "None", "null"):
            raw_num = ""
        # Se nel vecchio URL c'e' un riferimento tipo /$FILE/2007-04-19R1.pdf o Highlight=2009-02-03, estraiamolo se manca doc_number
        if not raw_num:
            m_file = re.search(r"/\$FILE/([^/?#]+?)\.pdf", u, re.IGNORECASE)
            if m_file:
                raw_num = m_file.group(1).strip()
            else:
                m_hl = re.search(r"Highlight=([^&#]+)", u, re.IGNORECASE)
                if m_hl:
                    raw_num = m_hl.group(1).strip()
        if raw_num:
            norm_num = raw_num.replace("/", "-").strip()
            return f"https://drs.faa.gov/search?input={quote(norm_num)}"
        if doc_title and str(doc_title).strip() not in ("", "-"):
            return f"https://drs.faa.gov/search?input={quote(str(doc_title).strip())}"
        return "https://drs.faa.gov/browse/ADFRAWD/doctypeDetails"

    if low.startswith("http://ad.easa.europa.eu/"):
        return "https://" + u[len("http://"):]

    if low.startswith("www."):
        return "https://" + u

    return u


def heal_legacy_web_links(conn):
    try:
        rows = conn.execute(
            """
            SELECT id, number, faa_ref, easa_ref, title, link_target
            FROM directives
            WHERE link_type = 'url'
              AND (LOWER(COALESCE(link_target, '')) LIKE '%airweb.faa.gov%'
                   OR LOWER(COALESCE(link_target, '')) LIKE '%rgl.faa.gov%'
                   OR LOWER(COALESCE(link_target, '')) LIKE 'http://ad.easa.europa.eu/%')
            """
        ).fetchall()
        updated = 0
        for r in rows:
            ref = r["number"] or r["faa_ref"] or r["easa_ref"]
            fixed = resolve_external_web_url(r["link_target"], ref, r["title"])
            if fixed and fixed != r["link_target"]:
                conn.execute("UPDATE directives SET link_target = ? WHERE id = ?", (fixed, r["id"]))
                updated += 1
        doc_rows = conn.execute(
            """
            SELECT id, title, link_target
            FROM documents
            WHERE link_type = 'url'
              AND (LOWER(COALESCE(link_target, '')) LIKE '%airweb.faa.gov%'
                   OR LOWER(COALESCE(link_target, '')) LIKE '%rgl.faa.gov%'
                   OR LOWER(COALESCE(link_target, '')) LIKE 'http://ad.easa.europa.eu/%')
            """
        ).fetchall()
        for r in doc_rows:
            fixed = resolve_external_web_url(r["link_target"], None, r["title"])
            if fixed and fixed != r["link_target"]:
                conn.execute("UPDATE documents SET link_target = ? WHERE id = ?", (fixed, r["id"]))
                updated += 1
        if updated:
            conn.commit()
    except Exception:
        pass


def _is_non_applicable_reason(val):
    if not val:
        return False
    s = str(val).strip()
    if not s or s == "-":
        return False
    low = s.lower()
    if low in ("applicable", "building phase", "when required", "if required", "if req.ed"):
        return False
    if low.startswith("if req:"):
        return False
    return True


def current_counter_for_ref(counters, ref):
    r = (ref or "airframe").strip().lower()
    if r in ("engine", "engine_tsoh"):
        return int(counters["engine_tsoh_min"]), "Motore TSOH"
    if r == "propeller":
        return int(counters["prop_tsoh_min"]), "Elica TSOH"
    return int(counters["airframe_min"]), "Cellula TTSN"


def format_tolerance_suffix(tol_days, tol_min):
    parts = []
    if tol_days is not None and int(tol_days) > 0:
        parts.append(f"{int(tol_days)}g")
    if tol_min is not None and int(tol_min) > 0:
        parts.append(fmt_hm(int(tol_min)))
    return f" ({' / '.join(parts)})" if parts else ""


def evaluate_task_schedule(
    today_date,
    ref_date,
    cur_min,
    proj_min,
    interval_days,
    interval_min,
    tol_days,
    tol_min,
    last_date_str,
    last_min,
):
    """
    Calcola scadenze, residui e stato separando chiaramente:
    - Scadenze orarie (interval_min): scadenza ore = last_min + interval_min;
      ore residue = scadenza_ore - contatore_riferimento (positivo = ore residue, negativo = superato).
    - Scadenze calendariali (interval_days): scadenza data = last_date + interval_days;
      giorni residui = (scadenza_data - data_riferimento).days.
    Se una voce non ha interval_days, non viene valutata a giorni (exp_date = "-", rem_days = "-").
    Se una voce non ha interval_min, non viene valutata a ore (exp_hm = "-", rem_hm = "-").
    """
    td = int(tol_days) if tol_days is not None else 0
    tm = int(tol_min) if tol_min is not None else 0

    exp_date_str = "-"
    rem_days = None
    if interval_days is not None and last_date_str:
        try:
            last_d = datetime.date.fromisoformat(last_date_str)
            exp_d = last_d + datetime.timedelta(days=int(interval_days))
            exp_date_str = exp_d.isoformat()
            rem_days = (exp_d - ref_date).days
        except ValueError:
            pass

    exp_hm_str = "-"
    rem_min_cur = None
    rem_min_proj = None
    if interval_min is not None and last_min is not None:
        due_min_val = int(last_min) + int(interval_min)
        exp_hm_str = fmt_hm(due_min_val)
        rem_min_cur = due_min_val - int(cur_min)
        rem_min_proj = due_min_val - int(proj_min)

    status = "OK"
    is_expired = False
    is_in_tol = False
    is_near = False

    if rem_min_proj is not None:
        if rem_min_proj < -tm:
            is_expired = True
        elif rem_min_proj < 0:
            is_in_tol = True
        elif rem_min_proj <= 300:
            is_near = True

    if rem_days is not None:
        if rem_days < -td:
            is_expired = True
        elif rem_days < 0:
            is_in_tol = True
        elif rem_days <= 30:
            is_near = True

    if is_expired:
        status = "SCADUTA"
    elif is_in_tol:
        status = "IN_TOLLERANZA"
    elif is_near:
        status = "IN_SCADENZA"

    return {
        "exp_date": exp_date_str,
        "exp_hm": exp_hm_str,
        "rem_days": rem_days,
        "rem_min_cur": rem_min_cur,
        "rem_min_proj": rem_min_proj,
        "status": status,
        "tol_suffix": format_tolerance_suffix(tol_days, tol_min),
    }


def project_tasks_at(conn, counters, target_date_str=None, add_flight_min=0, abs_counter_min=None):
    ensure_schema(conn)
    today = datetime.date.today()
    if target_date_str:
        try:
            ref_date = datetime.date.fromisoformat(target_date_str)
        except ValueError:
            ref_date = today
    else:
        ref_date = today

    rows = conn.execute("SELECT * FROM maintenance_tasks ORDER BY id ASC").fetchall()
    due_or_soon = []
    all_projected = []

    for r in rows:
        ref = (r["counter_ref"] or "airframe").strip().lower()
        cur_min, ref_label = current_counter_for_ref(counters, ref)

        if abs_counter_min is not None:
            proj_min = int(abs_counter_min)
        else:
            proj_min = cur_min + int(add_flight_min or 0)

        interval_days = int(r["interval_days"]) if r["interval_days"] is not None else None
        interval_min = int(r["interval_min"]) if r["interval_min"] is not None else None
        tol_days = int(r["tolerance_days"]) if r["tolerance_days"] is not None else 0
        tol_min = int(r["tolerance_min"]) if r["tolerance_min"] is not None else 0

        last_date_str = (r["last_date"] or "").strip() or None
        last_min = int(r["last_counter_min"]) if r["last_counter_min"] is not None else None

        ev = evaluate_task_schedule(
            today_date=today,
            ref_date=ref_date,
            cur_min=cur_min,
            proj_min=proj_min,
            interval_days=interval_days,
            interval_min=interval_min,
            tol_days=tol_days,
            tol_min=tol_min,
            last_date_str=last_date_str,
            last_min=last_min,
        )

        rem_days_val = ev["rem_days"]
        rem_min_val = ev["rem_min_proj"]

        item = {
            "id": r["id"],
            "task_name": r["task_name"],
            "ref": ref,
            "ref_label": ref_label,
            "exp_date": ev["exp_date"],
            "exp_hm": ev["exp_hm"],
            "rem_days": rem_days_val if rem_days_val is not None else "-",
            "rem_days_num": rem_days_val,
            "rem_hm": fmt_hm(rem_min_val) if rem_min_val is not None else "-",
            "rem_min_num": rem_min_val,
            "proj_hm": fmt_hm(proj_min),
            "status": ev["status"],
            "tol_suffix": ev.get("tol_suffix") or "",
        }
        all_projected.append(item)
        if ev["status"] in ("SCADUTA", "IN_TOLLERANZA", "IN_SCADENZA"):
            due_or_soon.append(item)

    return due_or_soon, all_projected, ref_date.isoformat()


EXCEL_PATH = os.environ.get(
    "EXCEL_PATH",
    r"\\nas3vis\\Aviation_App\\Maintenance Management PER AI.xlsx",
)


def is_flag_one(val):
    if val is None:
        return False
    s = str(val).strip().lower()
    return s in ("1", "1.0", "yes", "si", "sì", "true", "x")


def _clean_cell_str(val):
    if val is None:
        return None
    if isinstance(val, float) and val.is_integer():
        return str(int(val))
    s = str(val).strip()
    return s if s else None


def _norm_excel_date(val):
    if val is None:
        return None
    if isinstance(val, datetime.datetime):
        return val.date().isoformat()
    if isinstance(val, datetime.date):
        return val.isoformat()
    if isinstance(val, datetime.time):
        return None
    s = str(val).strip()
    if not s or s in ("-", "00:00:00"):
        return None
    for fmt in ("%Y-%m-%d", "%d/%m/%Y", "%d/%m/%y", "%m/%d/%Y"):
        try:
            return datetime.datetime.strptime(s[:10], fmt).date().isoformat()
        except ValueError:
            pass
    return s[:10]


def _norm_excel_minutes(val):
    if val is None:
        return None
    if isinstance(val, datetime.timedelta):
        return int(round(val.total_seconds() / 60.0))
    if isinstance(val, datetime.time):
        return val.hour * 60 + val.minute
    if isinstance(val, int):
        return int(val) * 60
    if isinstance(val, float):
        v = float(val)
        if v == 0:
            return 0
        if v.is_integer():
            return int(round(v)) * 60
        if 0 < abs(v) < 20:
            return int(round(v * 24 * 60))
        return int(round(v * 60))
    s = str(val).strip()
    if not s or s == "-":
        return None
    return parse_hm_to_minutes(s)


def _norm_excel_int(val):
    if val is None:
        return None
    s = str(val).strip()
    if not s or s == "-":
        return None
    try:
        return int(round(float(s.replace(",", "."))))
    except ValueError:
        return None


def sync_glasair_sb_from_workbook(conn, wb_path_or_bytes):
    import openpyxl

    wb = openpyxl.load_workbook(wb_path_or_bytes, data_only=True)
    sheet_name = None
    for name in wb.sheetnames:
        if name.strip().lower() == "glasair sb":
            sheet_name = name
            break
    if not sheet_name:
        raise ValueError(f"Foglio 'GLASAIR SB' non trovato (fogli presenti: {', '.join(wb.sheetnames)}).")

    ws = wb[sheet_name]
    # Header structure in 'GLASAIR SB':
    # Row 2: group headers (A='Glasair Service Bulletin', F='applicability', L='applied', N='expires', P='remaining', R='scaduti', S='note')
    # Row 3: subheaders (A='number', B='issue date', C='ATA', D='title', E='a/c ', F='none', G='building phase',
    #        H='when required', I='once', J='days', K='houres', L='days', M='houres', N='day', O='houres', P='days', Q='houres')
    # Data rows: 4..176 (173 rows)
    header_row = 3
    for r in range(1, min(10, ws.max_row + 1)):
        c1 = str(ws.cell(r, 1).value or "").strip().lower()
        c4 = str(ws.cell(r, 4).value or "").strip().lower()
        if c1 == "number" and c4 == "title":
            header_row = r
            break

    imported = []
    for r in range(header_row + 1, ws.max_row + 1):
        num_str = _clean_cell_str(ws.cell(r, 1).value)
        title_str = _clean_cell_str(ws.cell(r, 4).value)
        if not num_str and not title_str:
            continue

        issue_date = _norm_excel_date(ws.cell(r, 2).value)
        ata_str = _clean_cell_str(ws.cell(r, 3).value)
        ac_str = _clean_cell_str(ws.cell(r, 5).value)
        none_str = _clean_cell_str(ws.cell(r, 6).value)
        bp_str = "1" if is_flag_one(ws.cell(r, 7).value) else None
        wr_str = "1" if is_flag_one(ws.cell(r, 8).value) else None
        once_str = "1" if is_flag_one(ws.cell(r, 9).value) else None

        int_days = _norm_excel_int(ws.cell(r, 10).value)
        int_min = _norm_excel_minutes(ws.cell(r, 11).value)

        app_date = _norm_excel_date(ws.cell(r, 12).value)
        app_min = _norm_excel_minutes(ws.cell(r, 13).value)

        exp_date = _norm_excel_date(ws.cell(r, 14).value)
        exp_min = _norm_excel_minutes(ws.cell(r, 15).value)

        notes_str = _clean_cell_str(ws.cell(r, 19).value)

        # Hyperlink on number (col 1) or title (col 4)
        link_type = None
        link_target = None
        for c_chk in (1, 4):
            hl = ws.cell(r, c_chk).hyperlink
            if hl and hl.target:
                tgt = hl.target.strip()
                if tgt.lower().startswith("http"):
                    link_type = "url"
                    link_target = tgt
                else:
                    # Normalize file:///\nas3vis\Multimedia\Diegoeroplani\I-SKRD\Glasair Documents Management\SB\gsb061A.pdf
                    # -> relative path 'SB/gsb061A.pdf' under DOCS_ROOT
                    clean_t = tgt.replace("file:///", "").replace("file://", "")
                    clean_t = clean_t.replace("%20", " ").replace(chr(92), "/")
                    marker = "glasair documents management/"
                    low_t = clean_t.lower()
                    if marker in low_t:
                        rel_p = clean_t[low_t.index(marker) + len(marker):]
                        link_type = "nas_file"
                        link_target = rel_p
                    else:
                        link_type = "nas_file"
                        link_target = clean_t
                break

        app_summary = none_str if (none_str and none_str != "-") else (
            "Building Phase" if bp_str else ("When Required" if wr_str else None)
        )

        imported.append((
            "Glasair SB",
            num_str,
            issue_date,
            ata_str,
            title_str,
            ac_str,
            none_str,
            bp_str,
            wr_str,
            once_str,
            int_days,
            int_min,
            app_date,
            app_min,
            exp_date,
            exp_min,
            app_summary,
            link_type,
            link_target,
            notes_str,
        ))

    imported = imported[:173]
    if not imported:
        raise ValueError("Nessuna riga valida trovata nel foglio 'GLASAIR SB': nessuna modifica applicata al database.")

    ensure_schema(conn)
    conn.execute(
        """
        DELETE FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('glasair sb', 'glasair_sb', 'sb', 'glasair service bulletins', 'service bulletin')
           OR LOWER(COALESCE(category, '')) LIKE '%glasair%sb%'
        """
    )
    conn.executemany(
        """
        INSERT INTO directives
            (category, number, issue_date, ata, title, ac_model, none_reason, building_phase, when_required, once_flag,
             interval_days, interval_min, applied_date, applied_min, expires_date, expires_min, applicability, link_type, link_target, notes)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """,
        imported,
    )
    conn.commit()
    return len(imported), sheet_name


def get_glasair_sbs(conn, counters):
    ensure_schema(conn)
    today = datetime.date.today()
    cur_airframe_min = int(counters["airframe_min"])

    rows = conn.execute(
        """
        SELECT * FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('glasair sb', 'glasair_sb')
        ORDER BY id ASC
        """
    ).fetchall()

    result = []
    for r in rows:
        d = dict(r)
        none_val = (d.get("none_reason") or "").strip()
        is_excluded = _is_non_applicable_reason(none_val)

        bp_flag = "1" if is_flag_one(d.get("building_phase")) else ""
        wr_flag = "1" if is_flag_one(d.get("when_required")) else ""
        once_flag = "1" if is_flag_one(d.get("once_flag")) else ""

        int_days = int(d["interval_days"]) if d.get("interval_days") is not None else None
        int_min = int(d["interval_min"]) if d.get("interval_min") is not None else None

        app_date_str = (d.get("applied_date") or "").strip() or None
        app_min = int(d["applied_min"]) if d.get("applied_min") is not None else None
        is_applied = bool(app_date_str or app_min is not None)

        # Expires date: if interval_days is set and applied_date is set, calculate applied_date + interval_days
        # (matching Excel formula `=L+J` when J > 0; if J is empty, do not show bogus expiry unless explicitly set)
        exp_date_str = None
        if int_days is not None and int_days > 0 and app_date_str:
            try:
                app_d = datetime.date.fromisoformat(app_date_str[:10])
                exp_date_str = (app_d + datetime.timedelta(days=int_days)).isoformat()
            except ValueError:
                pass
        elif (d.get("expires_date") or "").strip() and int_days is not None and int_days > 0:
            exp_date_str = (d.get("expires_date") or "").strip()[:10]

        # Expires hours: if interval_min is set and applied_min is set, calculate applied_min + interval_min (`=K+M`)
        exp_min = None
        if int_min is not None and int_min > 0 and app_min is not None:
            exp_min = app_min + int_min
        elif d.get("expires_min") is not None and int_min is not None and int_min > 0:
            exp_min = int(d["expires_min"])

        rem_days = None
        if exp_date_str:
            try:
                exp_d = datetime.date.fromisoformat(exp_date_str)
                rem_days = (exp_d - today).days
            except ValueError:
                pass

        rem_min = None
        if exp_min is not None:
            rem_min = exp_min - cur_airframe_min

        rem_badge = ""
        if (rem_days is not None and rem_days < 0) or (rem_min is not None and rem_min < 0):
            rem_badge = "SCADUTA"
        elif (rem_days is not None and rem_days <= 30) or (rem_min is not None and rem_min <= 300):
            rem_badge = "IN_SCADENZA"
        elif rem_days is not None or rem_min is not None:
            rem_badge = "OK"

        d["ata_disp"] = (d.get("ata") or "").strip() or "-"
        d["ac_disp"] = (d.get("ac_model") or "").strip() or "-"
        d["none_disp"] = none_val if is_excluded else ""
        d["is_excluded"] = is_excluded
        d["bp_flag"] = bp_flag
        d["wr_flag"] = wr_flag
        d["once_flag"] = once_flag
        d["int_days_disp"] = str(int_days) if int_days is not None else "-"
        d["int_days_val"] = int_days if int_days is not None else ""
        d["int_hm_disp"] = fmt_hm(int_min) if int_min is not None else "-"
        d["int_hm_val"] = fmt_hm_input(int_min) if int_min is not None else ""
        d["is_applied"] = is_applied
        d["applied_date_disp"] = app_date_str or "-"
        d["applied_hm_disp"] = fmt_hm(app_min) if app_min is not None else "-"
        d["applied_hm_input"] = fmt_hm_input(app_min) if app_min is not None else ""
        d["expires_date_disp"] = exp_date_str or "-"
        d["expires_date_input"] = exp_date_str or ""
        d["expires_hm_disp"] = fmt_hm(exp_min) if exp_min is not None else "-"
        d["expires_hm_input"] = fmt_hm_input(exp_min) if exp_min is not None else ""
        d["rem_days"] = rem_days if rem_days is not None else "-"
        d["rem_hm"] = fmt_hm(rem_min) if rem_min is not None else "-"
        d["rem_badge"] = rem_badge
        d["notes"] = d.get("notes") or ""
        if d.get("link_type") == "url" and d.get("link_target"):
            d["link_target"] = resolve_external_web_url(d["link_target"], d.get("number"), d.get("title"))
        result.append(d)
    return result


def sync_engine_sb_from_workbook(conn, wb_path_or_bytes):
    import openpyxl

    wb = openpyxl.load_workbook(wb_path_or_bytes, data_only=True)
    sheet_name = None
    for name in wb.sheetnames:
        if name.strip().lower() == "engine sb":
            sheet_name = name
            break
    if not sheet_name:
        raise ValueError(f"Foglio 'ENGINE SB' non trovato (fogli presenti: {', '.join(wb.sheetnames)}).")

    ws = wb[sheet_name]
    header_row = 2
    for r in range(1, min(10, ws.max_row + 1)):
        c1 = str(ws.cell(r, 1).value or "").strip().lower()
        c3 = str(ws.cell(r, 3).value or "").strip().lower()
        if c1 == "number" and c3 == "title":
            header_row = r
            break

    imported = []
    for r in range(header_row + 1, ws.max_row + 1):
        num_str = _clean_cell_str(ws.cell(r, 1).value)
        title_str = _clean_cell_str(ws.cell(r, 3).value)
        if not num_str and not title_str:
            continue

        issue_date = _norm_excel_date(ws.cell(r, 2).value)
        none_str = _clean_cell_str(ws.cell(r, 4).value)
        if_req_raw = _clean_cell_str(ws.cell(r, 5).value)
        if_req_val = "1" if is_flag_one(if_req_raw) else if_req_raw
        once_str = "1" if is_flag_one(ws.cell(r, 6).value) else None

        int_days = _norm_excel_int(ws.cell(r, 7).value)
        int_min = _norm_excel_minutes(ws.cell(r, 8).value)

        app_date = _norm_excel_date(ws.cell(r, 9).value)
        app_min = _norm_excel_minutes(ws.cell(r, 10).value)

        exp_date = _norm_excel_date(ws.cell(r, 11).value)
        exp_min = _norm_excel_minutes(ws.cell(r, 12).value)

        notes_str = _clean_cell_str(ws.cell(r, 16).value)

        link_type = None
        link_target = None
        for c_chk in (1, 3):
            hl = ws.cell(r, c_chk).hyperlink
            if hl and hl.target:
                tgt = hl.target.strip()
                if tgt.lower().startswith("http"):
                    link_type = "url"
                    link_target = tgt
                else:
                    clean_t = tgt.replace("file:///", "").replace("file://", "")
                    clean_t = clean_t.replace("%20", " ").replace(chr(92), "/")
                    marker = "glasair documents management/"
                    low_t = clean_t.lower()
                    if marker in low_t:
                        rel_p = clean_t[low_t.index(marker) + len(marker):]
                        link_type = "nas_file"
                        link_target = rel_p
                    else:
                        link_type = "nas_file"
                        link_target = clean_t
                break

        app_summary = none_str if (none_str and none_str.strip() != "-") else (
            f"If req: {if_req_val}" if if_req_val else None
        )

        imported.append((
            "ENGINE_SB",
            num_str,
            issue_date,
            title_str,
            none_str,
            if_req_val,
            once_str,
            int_days,
            int_min,
            app_date,
            app_min,
            exp_date,
            exp_min,
            app_summary,
            link_type,
            link_target,
            notes_str,
        ))

    if not imported:
        raise ValueError("Nessuna riga valida trovata nel foglio 'ENGINE SB': nessuna modifica applicata al database.")

    backup_db_file()
    ensure_schema(conn)
    conn.execute(
        """
        DELETE FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('engine_sb', 'engine sb')
        """
    )
    conn.executemany(
        """
        INSERT INTO directives
            (category, number, issue_date, title, none_reason, when_required, once_flag,
             interval_days, interval_min, applied_date, applied_min, expires_date, expires_min, applicability, link_type, link_target, notes)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """,
        imported,
    )
    conn.commit()
    return len(imported), sheet_name


def get_engine_sbs(conn, counters):
    ensure_schema(conn)
    today = datetime.date.today()
    cur_engine_tosn_min = int(counters["engine_tosn_min"])

    rows = conn.execute(
        """
        SELECT * FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('engine_sb', 'engine sb')
        ORDER BY id ASC
        """
    ).fetchall()

    if not rows and os.path.exists(EXCEL_PATH):
        try:
            sync_engine_sb_from_workbook(conn, EXCEL_PATH)
            rows = conn.execute(
                """
                SELECT * FROM directives
                WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('engine_sb', 'engine sb')
                ORDER BY id ASC
                """
            ).fetchall()
        except Exception:
            pass

    result = []
    for r in rows:
        d = dict(r)
        none_val = (d.get("none_reason") if d.get("none_reason") is not None else (d.get("applicability") or "")).strip()
        is_excluded = _is_non_applicable_reason(none_val)

        wr_raw = (d.get("when_required") or "").strip()
        wr_flag = "1" if is_flag_one(wr_raw) else wr_raw
        once_flag = "1" if is_flag_one(d.get("once_flag")) else ""

        int_days = int(d["interval_days"]) if d.get("interval_days") is not None else None
        int_min = int(d["interval_min"]) if d.get("interval_min") is not None else None

        app_date_str = (d.get("applied_date") or "").strip() or None
        app_min = int(d["applied_min"]) if d.get("applied_min") is not None else None
        is_applied = bool(app_date_str or app_min is not None)

        exp_date_str = None
        if int_days is not None and int_days > 0 and app_date_str:
            try:
                app_d = datetime.date.fromisoformat(app_date_str[:10])
                exp_date_str = (app_d + datetime.timedelta(days=int_days)).isoformat()
            except ValueError:
                pass
        elif (d.get("expires_date") or "").strip() and int_days is not None and int_days > 0:
            exp_date_str = (d.get("expires_date") or "").strip()[:10]

        exp_min = None
        if int_min is not None and int_min > 0 and app_min is not None:
            exp_min = app_min + int_min
        elif d.get("expires_min") is not None and int_min is not None and int_min > 0:
            exp_min = int(d["expires_min"])

        rem_days = None
        if exp_date_str:
            try:
                exp_d = datetime.date.fromisoformat(exp_date_str)
                rem_days = (exp_d - today).days
            except ValueError:
                pass

        rem_min = None
        if exp_min is not None:
            rem_min = exp_min - cur_engine_tosn_min

        rem_badge = ""
        if (rem_days is not None and rem_days < 0) or (rem_min is not None and rem_min < 0):
            rem_badge = "SCADUTA"
        elif (rem_days is not None and rem_days <= 30) or (rem_min is not None and rem_min <= 300):
            rem_badge = "IN_SCADENZA"
        elif rem_days is not None or rem_min is not None:
            rem_badge = "OK"

        d["none_disp"] = none_val if is_excluded else ""
        d["is_excluded"] = is_excluded
        d["wr_flag"] = wr_flag
        d["once_flag"] = once_flag
        d["int_days_disp"] = str(int_days) if int_days is not None else "-"
        d["int_days_val"] = int_days if int_days is not None else ""
        d["int_hm_disp"] = fmt_hm(int_min) if int_min is not None else "-"
        d["int_hm_val"] = fmt_hm_input(int_min) if int_min is not None else ""
        d["is_applied"] = is_applied
        d["applied_date_disp"] = app_date_str or "-"
        d["applied_hm_disp"] = fmt_hm(app_min) if app_min is not None else "-"
        d["applied_hm_input"] = fmt_hm_input(app_min) if app_min is not None else ""
        d["expires_date_disp"] = exp_date_str or "-"
        d["expires_date_input"] = exp_date_str or ""
        d["expires_hm_disp"] = fmt_hm(exp_min) if exp_min is not None else "-"
        d["expires_hm_input"] = fmt_hm_input(exp_min) if exp_min is not None else ""
        d["rem_days"] = rem_days if rem_days is not None else "-"
        d["rem_hm"] = fmt_hm(rem_min) if rem_min is not None else "-"
        d["rem_badge"] = rem_badge
        d["notes"] = d.get("notes") or ""
        if d.get("link_type") == "url" and d.get("link_target"):
            d["link_target"] = resolve_external_web_url(d["link_target"], d.get("number"), d.get("title"))
        result.append(d)
    return result


def _normalize_nas_or_url(raw_target, doc_number=None, doc_title=None):
    if not raw_target:
        return None, None
    tgt = str(raw_target).strip()
    if not tgt:
        return None, None
    if tgt.lower().startswith("http://") or tgt.lower().startswith("https://") or tgt.lower().startswith("www."):
        return "url", resolve_external_web_url(tgt, doc_number, doc_title)
    clean_t = tgt.replace("file:///", "").replace("file://", "")
    clean_t = clean_t.replace("%20", " ").replace(chr(92), "/")
    marker = "glasair documents management/"
    low_t = clean_t.lower()
    if marker in low_t:
        return "nas_file", clean_t[low_t.index(marker) + len(marker):]
    return "nas_file", clean_t


def _format_ad_ref_cell(val):
    if val is None:
        return None
    if isinstance(val, datetime.datetime):
        return val.date().isoformat()
    if isinstance(val, datetime.date):
        return val.isoformat()
    s = str(val).strip()
    return s if s else None


def sync_engine_ad_from_workbook(conn, wb_path_or_bytes):
    import openpyxl

    wb = openpyxl.load_workbook(wb_path_or_bytes, data_only=True)
    sheet_name = None
    for name in wb.sheetnames:
        if name.strip().lower() == "engine ad":
            sheet_name = name
            break
    if not sheet_name:
        raise ValueError(f"Foglio 'ENGINE AD' non trovato (fogli presenti: {', '.join(wb.sheetnames)}).")

    ws = wb[sheet_name]
    # Header structure in 'ENGINE AD':
    # Row 4: group headers (A='Airworthiness Directives (FAA) reference', D='EASA reference', E='SB reference',
    #        F='applicability', K='applied', M='expires', O='remaining', Q='scaduti', R='NOTE')
    # Row 5: subheaders (A='number', B='issue date', C='title', F='none', G='if required', H='once',
    #        I='days', J='houres', K='days', L='houres', M='day', N='houres', O='days', P='houres')
    header_row = 5
    for r in range(1, min(10, ws.max_row + 1)):
        c1 = str(ws.cell(r, 1).value or "").strip().lower()
        c3 = str(ws.cell(r, 3).value or "").strip().lower()
        if c1 == "number" and c3 == "title":
            header_row = r
            break

    imported = []
    for r in range(header_row + 1, ws.max_row + 1):
        num_str = _format_ad_ref_cell(ws.cell(r, 1).value)
        title_str = _clean_cell_str(ws.cell(r, 3).value)
        easa_str = _format_ad_ref_cell(ws.cell(r, 4).value)
        sb_str = _clean_cell_str(ws.cell(r, 5).value)
        if not any(x is not None for x in (num_str, title_str, easa_str, sb_str)):
            continue

        issue_date = _norm_excel_date(ws.cell(r, 2).value)
        none_str = _clean_cell_str(ws.cell(r, 6).value)
        if_req_raw = _clean_cell_str(ws.cell(r, 7).value)
        if_req_val = "1" if is_flag_one(if_req_raw) else if_req_raw
        once_str = "1" if is_flag_one(ws.cell(r, 8).value) else None

        int_days = _norm_excel_int(ws.cell(r, 9).value)
        int_min = _norm_excel_minutes(ws.cell(r, 10).value)

        app_date = _norm_excel_date(ws.cell(r, 11).value)
        app_min = _norm_excel_minutes(ws.cell(r, 12).value)

        exp_date = _norm_excel_date(ws.cell(r, 13).value)
        exp_min = _norm_excel_minutes(ws.cell(r, 14).value)

        notes_str = _clean_cell_str(ws.cell(r, 18).value)

        # Hyperlinks: Col 1 (FAA AD), Col 4 (EASA AD), Col 5 (SB ref)
        hl_faa = ws.cell(r, 1).hyperlink.target if (ws.cell(r, 1).hyperlink and ws.cell(r, 1).hyperlink.target) else None
        hl_easa = ws.cell(r, 4).hyperlink.target if (ws.cell(r, 4).hyperlink and ws.cell(r, 4).hyperlink.target) else None
        hl_sb = ws.cell(r, 5).hyperlink.target if (ws.cell(r, 5).hyperlink and ws.cell(r, 5).hyperlink.target) else None

        ltype_faa, ltgt_faa = _normalize_nas_or_url(hl_faa, num_str, title_str)
        _, ltgt_easa = _normalize_nas_or_url(hl_easa, easa_str, title_str)
        _, ltgt_sb = _normalize_nas_or_url(hl_sb, sb_str, title_str)

        # Primary link_type/link_target fallback (FAA if present, else EASA, else SB)
        if ltgt_faa:
            primary_ltype, primary_ltgt = ltype_faa, ltgt_faa
        elif ltgt_easa:
            primary_ltype, primary_ltgt = _normalize_nas_or_url(hl_easa)
        elif ltgt_sb:
            primary_ltype, primary_ltgt = _normalize_nas_or_url(hl_sb)
        else:
            primary_ltype, primary_ltgt = None, None

        app_summary = none_str if (none_str and none_str.strip() != "-") else (
            f"If req: {if_req_val}" if if_req_val else None
        )

        imported.append((
            "ENGINE_AD",
            num_str,
            issue_date,
            title_str,
            num_str,
            easa_str,
            sb_str,
            none_str,
            if_req_val,
            once_str,
            int_days,
            int_min,
            app_date,
            app_min,
            exp_date,
            exp_min,
            app_summary,
            primary_ltype,
            primary_ltgt,
            ltgt_easa,
            ltgt_sb,
            notes_str,
        ))

    if not imported:
        raise ValueError("Nessuna riga valida trovata nel foglio 'ENGINE AD': nessuna modifica applicata al database.")

    backup_db_file()
    ensure_schema(conn)
    conn.execute(
        """
        DELETE FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('engine_ad', 'engine ad')
        """
    )
    conn.executemany(
        """
        INSERT INTO directives
            (category, number, issue_date, title, faa_ref, easa_ref, sb_ref, none_reason, when_required, once_flag,
             interval_days, interval_min, applied_date, applied_min, expires_date, expires_min,
             applicability, link_type, link_target, easa_link, sb_link, notes)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """,
        imported,
    )
    conn.commit()
    return len(imported), sheet_name


def get_engine_ads(conn, counters):
    ensure_schema(conn)
    today = datetime.date.today()
    cur_engine_tosn_min = int(counters["engine_tosn_min"])

    rows = conn.execute(
        """
        SELECT * FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('engine_ad', 'engine ad')
        ORDER BY id ASC
        """
    ).fetchall()

    if not rows and os.path.exists(EXCEL_PATH):
        try:
            sync_engine_ad_from_workbook(conn, EXCEL_PATH)
            rows = conn.execute(
                """
                SELECT * FROM directives
                WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('engine_ad', 'engine ad')
                ORDER BY id ASC
                """
            ).fetchall()
        except Exception:
            pass

    result = []
    for r in rows:
        d = dict(r)
        none_val = (d.get("none_reason") if d.get("none_reason") is not None else (d.get("applicability") or "")).strip()
        is_excluded = _is_non_applicable_reason(none_val)

        wr_raw = (d.get("when_required") or "").strip()
        wr_flag = "1" if is_flag_one(wr_raw) else wr_raw
        once_flag = "1" if is_flag_one(d.get("once_flag")) else ""

        int_days = int(d["interval_days"]) if d.get("interval_days") is not None else None
        int_min = int(d["interval_min"]) if d.get("interval_min") is not None else None

        app_date_str = (d.get("applied_date") or "").strip() or None
        app_min = int(d["applied_min"]) if d.get("applied_min") is not None else None
        is_applied = bool(app_date_str or app_min is not None)

        exp_date_str = None
        if int_days is not None and int_days > 0 and app_date_str:
            try:
                app_d = datetime.date.fromisoformat(app_date_str[:10])
                exp_date_str = (app_d + datetime.timedelta(days=int_days)).isoformat()
            except ValueError:
                pass
        elif (d.get("expires_date") or "").strip() and int_days is not None and int_days > 0:
            exp_date_str = (d.get("expires_date") or "").strip()[:10]

        exp_min = None
        if int_min is not None and int_min > 0 and app_min is not None:
            exp_min = app_min + int_min
        elif d.get("expires_min") is not None and int_min is not None and int_min > 0:
            exp_min = int(d["expires_min"])

        rem_days = None
        if exp_date_str:
            try:
                exp_d = datetime.date.fromisoformat(exp_date_str)
                rem_days = (exp_d - today).days
            except ValueError:
                pass

        rem_min = None
        if exp_min is not None:
            rem_min = exp_min - cur_engine_tosn_min

        rem_badge = ""
        if (rem_days is not None and rem_days < 0) or (rem_min is not None and rem_min < 0):
            rem_badge = "SCADUTA"
        elif (rem_days is not None and rem_days <= 30) or (rem_min is not None and rem_min <= 300):
            rem_badge = "IN_SCADENZA"
        elif rem_days is not None or rem_min is not None:
            rem_badge = "OK"

        d["num_disp"] = (d.get("number") or d.get("faa_ref") or "").strip() or "-"
        d["easa_disp"] = (d.get("easa_ref") or "").strip() or "-"
        d["sb_disp"] = (d.get("sb_ref") or "").strip() or "-"
        d["none_disp"] = none_val if is_excluded else ""
        d["is_excluded"] = is_excluded
        d["wr_flag"] = wr_flag
        d["once_flag"] = once_flag
        d["int_days_disp"] = str(int_days) if int_days is not None else "-"
        d["int_days_val"] = int_days if int_days is not None else ""
        d["int_hm_disp"] = fmt_hm(int_min) if int_min is not None else "-"
        d["int_hm_val"] = fmt_hm_input(int_min) if int_min is not None else ""
        d["is_applied"] = is_applied
        d["applied_date_disp"] = app_date_str or "-"
        d["applied_hm_disp"] = fmt_hm(app_min) if app_min is not None else "-"
        d["applied_hm_input"] = fmt_hm_input(app_min) if app_min is not None else ""
        d["expires_date_disp"] = exp_date_str or "-"
        d["expires_date_input"] = exp_date_str or ""
        d["expires_hm_disp"] = fmt_hm(exp_min) if exp_min is not None else "-"
        d["expires_hm_input"] = fmt_hm_input(exp_min) if exp_min is not None else ""
        d["rem_days"] = rem_days if rem_days is not None else "-"
        d["rem_hm"] = fmt_hm(rem_min) if rem_min is not None else "-"
        d["rem_badge"] = rem_badge
        d["notes"] = d.get("notes") or ""
        d["easa_link"] = d.get("easa_link") or ""
        d["sb_link"] = d.get("sb_link") or ""
        if d.get("link_type") == "url" and d.get("link_target"):
            d["link_target"] = resolve_external_web_url(d["link_target"], d.get("number") or d.get("faa_ref"), d.get("title"))
        result.append(d)
    return result


def sync_propeller_sb_from_workbook(conn, wb_path_or_bytes):
    import openpyxl

    wb = openpyxl.load_workbook(wb_path_or_bytes, data_only=True)
    sheet_name = None
    for name in wb.sheetnames:
        if name.strip().lower() == "propeller sb":
            sheet_name = name
            break
    if not sheet_name:
        raise ValueError(f"Foglio 'PROPELLER SB' non trovato (fogli presenti: {', '.join(wb.sheetnames)}).")

    ws = wb[sheet_name]
    header_row = 2
    for r in range(1, min(10, ws.max_row + 1)):
        c1 = str(ws.cell(r, 1).value or "").strip().lower()
        c3 = str(ws.cell(r, 3).value or "").strip().lower()
        if c1 == "number" and c3 == "title":
            header_row = r
            break

    imported = []
    for r in range(header_row + 1, ws.max_row + 1):
        num_str = _clean_cell_str(ws.cell(r, 1).value)
        title_str = _clean_cell_str(ws.cell(r, 3).value)
        if not num_str and not title_str:
            continue

        issue_date = _norm_excel_date(ws.cell(r, 2).value)
        none_str = _clean_cell_str(ws.cell(r, 4).value)
        if_req_raw = _clean_cell_str(ws.cell(r, 5).value)
        if_req_val = "1" if is_flag_one(if_req_raw) else if_req_raw
        once_str = "1" if is_flag_one(ws.cell(r, 6).value) else None

        int_days = _norm_excel_int(ws.cell(r, 7).value)
        int_min = _norm_excel_minutes(ws.cell(r, 8).value)

        app_date = _norm_excel_date(ws.cell(r, 9).value)
        app_min = _norm_excel_minutes(ws.cell(r, 10).value)

        exp_date = _norm_excel_date(ws.cell(r, 11).value)
        exp_min = _norm_excel_minutes(ws.cell(r, 12).value)

        notes_str = _clean_cell_str(ws.cell(r, 16).value)

        link_type = None
        link_target = None
        for c_chk in (1, 3):
            hl = ws.cell(r, c_chk).hyperlink
            if hl and hl.target:
                link_type, link_target = _normalize_nas_or_url(hl.target, num_str, title_str)
                break

        app_summary = none_str if _is_non_applicable_reason(none_str) else (
            f"If req: {if_req_val}" if if_req_val else None
        )

        imported.append((
            "PROPELLER_SB",
            num_str,
            issue_date,
            title_str,
            none_str,
            if_req_val,
            once_str,
            int_days,
            int_min,
            app_date,
            app_min,
            exp_date,
            exp_min,
            app_summary,
            link_type,
            link_target,
            notes_str,
        ))

    if not imported:
        raise ValueError("Nessuna riga valida trovata nel foglio 'PROPELLER SB': nessuna modifica applicata al database.")

    backup_db_file()
    ensure_schema(conn)
    conn.execute(
        """
        DELETE FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('propeller_sb', 'propeller sb')
        """
    )
    conn.executemany(
        """
        INSERT INTO directives
            (category, number, issue_date, title, none_reason, when_required, once_flag,
             interval_days, interval_min, applied_date, applied_min, expires_date, expires_min, applicability, link_type, link_target, notes)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """,
        imported,
    )
    conn.commit()
    return len(imported), sheet_name


def get_propeller_sbs(conn, counters):
    ensure_schema(conn)
    today = datetime.date.today()
    cur_prop_tsoh_min = int(counters["prop_tsoh_min"])

    rows = conn.execute(
        """
        SELECT * FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('propeller_sb', 'propeller sb')
        ORDER BY id ASC
        """
    ).fetchall()

    if not rows and os.path.exists(EXCEL_PATH):
        try:
            sync_propeller_sb_from_workbook(conn, EXCEL_PATH)
            rows = conn.execute(
                """
                SELECT * FROM directives
                WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('propeller_sb', 'propeller sb')
                ORDER BY id ASC
                """
            ).fetchall()
        except Exception:
            pass

    result = []
    for r in rows:
        d = dict(r)
        none_val = (d.get("none_reason") if d.get("none_reason") is not None else (d.get("applicability") or "")).strip()
        is_excluded = _is_non_applicable_reason(none_val)

        wr_raw = (d.get("when_required") or "").strip()
        wr_flag = "1" if is_flag_one(wr_raw) else wr_raw
        once_flag = "1" if is_flag_one(d.get("once_flag")) else ""

        int_days = int(d["interval_days"]) if d.get("interval_days") is not None else None
        int_min = int(d["interval_min"]) if d.get("interval_min") is not None else None

        app_date_str = (d.get("applied_date") or "").strip() or None
        app_min = int(d["applied_min"]) if d.get("applied_min") is not None else None
        is_applied = bool(app_date_str or app_min is not None)

        exp_date_str = None
        if int_days is not None and int_days > 0 and app_date_str:
            try:
                app_d = datetime.date.fromisoformat(app_date_str[:10])
                exp_date_str = (app_d + datetime.timedelta(days=int_days)).isoformat()
            except ValueError:
                pass
        elif (d.get("expires_date") or "").strip() and int_days is not None and int_days > 0:
            exp_date_str = (d.get("expires_date") or "").strip()[:10]

        exp_min = None
        if int_min is not None and int_min > 0 and app_min is not None:
            exp_min = app_min + int_min
        elif d.get("expires_min") is not None and int_min is not None and int_min > 0:
            exp_min = int(d["expires_min"])

        rem_days = None
        if exp_date_str:
            try:
                exp_d = datetime.date.fromisoformat(exp_date_str)
                rem_days = (exp_d - today).days
            except ValueError:
                pass

        rem_min = None
        if exp_min is not None:
            rem_min = exp_min - cur_prop_tsoh_min

        rem_badge = ""
        if (rem_days is not None and rem_days < 0) or (rem_min is not None and rem_min < 0):
            rem_badge = "SCADUTA"
        elif (rem_days is not None and rem_days <= 30) or (rem_min is not None and rem_min <= 300):
            rem_badge = "IN_SCADENZA"
        elif rem_days is not None or rem_min is not None:
            rem_badge = "OK"

        d["none_disp"] = none_val if is_excluded else ""
        d["is_excluded"] = is_excluded
        d["wr_flag"] = wr_flag
        d["once_flag"] = once_flag
        d["int_days_disp"] = str(int_days) if int_days is not None else "-"
        d["int_days_val"] = int_days if int_days is not None else ""
        d["int_hm_disp"] = fmt_hm(int_min) if int_min is not None else "-"
        d["int_hm_val"] = fmt_hm_input(int_min) if int_min is not None else ""
        d["is_applied"] = is_applied
        d["applied_date_disp"] = app_date_str or "-"
        d["applied_hm_disp"] = fmt_hm(app_min) if app_min is not None else "-"
        d["applied_hm_input"] = fmt_hm_input(app_min) if app_min is not None else ""
        d["expires_date_disp"] = exp_date_str or "-"
        d["expires_date_input"] = exp_date_str or ""
        d["expires_hm_disp"] = fmt_hm(exp_min) if exp_min is not None else "-"
        d["expires_hm_input"] = fmt_hm_input(exp_min) if exp_min is not None else ""
        d["rem_days"] = rem_days if rem_days is not None else "-"
        d["rem_hm"] = fmt_hm(rem_min) if rem_min is not None else "-"
        d["rem_badge"] = rem_badge
        d["notes"] = d.get("notes") or ""
        if d.get("link_type") == "url" and d.get("link_target"):
            d["link_target"] = resolve_external_web_url(d["link_target"], d.get("number"), d.get("title"))
        result.append(d)
    return result


def sync_propeller_ad_from_workbook(conn, wb_path_or_bytes):
    import openpyxl

    wb = openpyxl.load_workbook(wb_path_or_bytes, data_only=True)
    sheet_name = None
    for name in wb.sheetnames:
        if name.strip().lower() == "propeller ad":
            sheet_name = name
            break
    if not sheet_name:
        raise ValueError(f"Foglio 'PROPELLER AD' non trovato (fogli presenti: {', '.join(wb.sheetnames)}).")

    ws = wb[sheet_name]
    header_row = 5
    for r in range(1, min(10, ws.max_row + 1)):
        c1 = str(ws.cell(r, 1).value or "").strip().lower()
        c3 = str(ws.cell(r, 3).value or "").strip().lower()
        if c1 == "number" and c3 == "title":
            header_row = r
            break

    imported = []
    for r in range(header_row + 1, ws.max_row + 1):
        num_str = _format_ad_ref_cell(ws.cell(r, 1).value)
        title_str = _clean_cell_str(ws.cell(r, 3).value)
        easa_str = _format_ad_ref_cell(ws.cell(r, 4).value)
        sb_str = _clean_cell_str(ws.cell(r, 5).value)
        if not any(x is not None for x in (num_str, title_str, easa_str, sb_str)):
            continue

        issue_date = _norm_excel_date(ws.cell(r, 2).value)
        none_str = _clean_cell_str(ws.cell(r, 6).value)
        if_req_raw = _clean_cell_str(ws.cell(r, 7).value)
        if_req_val = "1" if is_flag_one(if_req_raw) else if_req_raw
        once_str = "1" if is_flag_one(ws.cell(r, 8).value) else None

        int_days = _norm_excel_int(ws.cell(r, 9).value)
        int_min = _norm_excel_minutes(ws.cell(r, 10).value)

        app_date = _norm_excel_date(ws.cell(r, 11).value)
        app_min = _norm_excel_minutes(ws.cell(r, 12).value)

        exp_date = _norm_excel_date(ws.cell(r, 13).value)
        exp_min = _norm_excel_minutes(ws.cell(r, 14).value)

        notes_str = _clean_cell_str(ws.cell(r, 18).value)

        hl_faa = ws.cell(r, 1).hyperlink.target if (ws.cell(r, 1).hyperlink and ws.cell(r, 1).hyperlink.target) else None
        hl_easa = ws.cell(r, 4).hyperlink.target if (ws.cell(r, 4).hyperlink and ws.cell(r, 4).hyperlink.target) else None
        hl_sb = ws.cell(r, 5).hyperlink.target if (ws.cell(r, 5).hyperlink and ws.cell(r, 5).hyperlink.target) else None

        ltype_faa, ltgt_faa = _normalize_nas_or_url(hl_faa, num_str, title_str)
        _, ltgt_easa = _normalize_nas_or_url(hl_easa, easa_str, title_str)
        _, ltgt_sb = _normalize_nas_or_url(hl_sb, sb_str, title_str)

        if ltgt_faa:
            primary_ltype, primary_ltgt = ltype_faa, ltgt_faa
        elif ltgt_easa:
            primary_ltype, primary_ltgt = _normalize_nas_or_url(hl_easa)
        elif ltgt_sb:
            primary_ltype, primary_ltgt = _normalize_nas_or_url(hl_sb)
        else:
            primary_ltype, primary_ltgt = None, None

        app_summary = none_str if _is_non_applicable_reason(none_str) else (
            f"If req: {if_req_val}" if if_req_val else None
        )

        imported.append((
            "PROPELLER_AD",
            num_str,
            issue_date,
            title_str,
            num_str,
            easa_str,
            sb_str,
            none_str,
            if_req_val,
            once_str,
            int_days,
            int_min,
            app_date,
            app_min,
            exp_date,
            exp_min,
            app_summary,
            primary_ltype,
            primary_ltgt,
            ltgt_easa,
            ltgt_sb,
            notes_str,
        ))

    if not imported:
        raise ValueError("Nessuna riga valida trovata nel foglio 'PROPELLER AD': nessuna modifica applicata al database.")

    backup_db_file()
    ensure_schema(conn)
    conn.execute(
        """
        DELETE FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('propeller_ad', 'propeller ad')
        """
    )
    conn.executemany(
        """
        INSERT INTO directives
            (category, number, issue_date, title, faa_ref, easa_ref, sb_ref, none_reason, when_required, once_flag,
             interval_days, interval_min, applied_date, applied_min, expires_date, expires_min,
             applicability, link_type, link_target, easa_link, sb_link, notes)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """,
        imported,
    )
    conn.commit()
    return len(imported), sheet_name


def get_propeller_ads(conn, counters):
    ensure_schema(conn)
    today = datetime.date.today()
    cur_prop_tsoh_min = int(counters["prop_tsoh_min"])

    rows = conn.execute(
        """
        SELECT * FROM directives
        WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('propeller_ad', 'propeller ad')
        ORDER BY id ASC
        """
    ).fetchall()

    if not rows and os.path.exists(EXCEL_PATH):
        try:
            sync_propeller_ad_from_workbook(conn, EXCEL_PATH)
            rows = conn.execute(
                """
                SELECT * FROM directives
                WHERE LOWER(TRIM(COALESCE(category, ''))) IN ('propeller_ad', 'propeller ad')
                ORDER BY id ASC
                """
            ).fetchall()
        except Exception:
            pass

    result = []
    for r in rows:
        d = dict(r)
        none_val = (d.get("none_reason") if d.get("none_reason") is not None else (d.get("applicability") or "")).strip()
        is_excluded = _is_non_applicable_reason(none_val)

        wr_raw = (d.get("when_required") or "").strip()
        wr_flag = "1" if is_flag_one(wr_raw) else wr_raw
        once_flag = "1" if is_flag_one(d.get("once_flag")) else ""

        int_days = int(d["interval_days"]) if d.get("interval_days") is not None else None
        int_min = int(d["interval_min"]) if d.get("interval_min") is not None else None

        app_date_str = (d.get("applied_date") or "").strip() or None
        app_min = int(d["applied_min"]) if d.get("applied_min") is not None else None
        is_applied = bool(app_date_str or app_min is not None)

        exp_date_str = None
        if int_days is not None and int_days > 0 and app_date_str:
            try:
                app_d = datetime.date.fromisoformat(app_date_str[:10])
                exp_date_str = (app_d + datetime.timedelta(days=int_days)).isoformat()
            except ValueError:
                pass
        elif (d.get("expires_date") or "").strip() and int_days is not None and int_days > 0:
            exp_date_str = (d.get("expires_date") or "").strip()[:10]

        exp_min = None
        if int_min is not None and int_min > 0 and app_min is not None:
            exp_min = app_min + int_min
        elif d.get("expires_min") is not None and int_min is not None and int_min > 0:
            exp_min = int(d["expires_min"])

        rem_days = None
        if exp_date_str:
            try:
                exp_d = datetime.date.fromisoformat(exp_date_str)
                rem_days = (exp_d - today).days
            except ValueError:
                pass

        rem_min = None
        if exp_min is not None:
            rem_min = exp_min - cur_prop_tsoh_min

        rem_badge = ""
        if (rem_days is not None and rem_days < 0) or (rem_min is not None and rem_min < 0):
            rem_badge = "SCADUTA"
        elif (rem_days is not None and rem_days <= 30) or (rem_min is not None and rem_min <= 300):
            rem_badge = "IN_SCADENZA"
        elif rem_days is not None or rem_min is not None:
            rem_badge = "OK"

        d["num_disp"] = (d.get("number") or d.get("faa_ref") or "").strip() or "-"
        d["easa_disp"] = (d.get("easa_ref") or "").strip() or "-"
        d["sb_disp"] = (d.get("sb_ref") or "").strip() or "-"
        d["none_disp"] = none_val if is_excluded else ""
        d["is_excluded"] = is_excluded
        d["wr_flag"] = wr_flag
        d["once_flag"] = once_flag
        d["int_days_disp"] = str(int_days) if int_days is not None else "-"
        d["int_days_val"] = int_days if int_days is not None else ""
        d["int_hm_disp"] = fmt_hm(int_min) if int_min is not None else "-"
        d["int_hm_val"] = fmt_hm_input(int_min) if int_min is not None else ""
        d["is_applied"] = is_applied
        d["applied_date_disp"] = app_date_str or "-"
        d["applied_hm_disp"] = fmt_hm(app_min) if app_min is not None else "-"
        d["applied_hm_input"] = fmt_hm_input(app_min) if app_min is not None else ""
        d["expires_date_disp"] = exp_date_str or "-"
        d["expires_date_input"] = exp_date_str or ""
        d["expires_hm_disp"] = fmt_hm(exp_min) if exp_min is not None else "-"
        d["expires_hm_input"] = fmt_hm_input(exp_min) if exp_min is not None else ""
        d["rem_days"] = rem_days if rem_days is not None else "-"
        d["rem_hm"] = fmt_hm(rem_min) if rem_min is not None else "-"
        d["rem_badge"] = rem_badge
        d["notes"] = d.get("notes") or ""
        d["easa_link"] = d.get("easa_link") or ""
        d["sb_link"] = d.get("sb_link") or ""
        if d.get("link_type") == "url" and d.get("link_target"):
            d["link_target"] = resolve_external_web_url(d["link_target"], d.get("number") or d.get("faa_ref"), d.get("title"))
        result.append(d)
    return result


def compute_tasks(conn, counters):
    ensure_schema(conn)
    today = datetime.date.today()
    rows = conn.execute("SELECT * FROM maintenance_tasks ORDER BY id ASC").fetchall()
    result = []
    for r in rows:
        ref = (r["counter_ref"] or "airframe").strip().lower()
        cur_min, ref_label = current_counter_for_ref(counters, ref)

        interval_days = int(r["interval_days"]) if r["interval_days"] is not None else None
        interval_min = int(r["interval_min"]) if r["interval_min"] is not None else None
        tol_days = int(r["tolerance_days"]) if r["tolerance_days"] is not None else 0
        tol_min = int(r["tolerance_min"]) if r["tolerance_min"] is not None else 0

        last_date_str = (r["last_date"] or "").strip() or None
        last_min = int(r["last_counter_min"]) if r["last_counter_min"] is not None else None

        ev = evaluate_task_schedule(
            today_date=today,
            ref_date=today,
            cur_min=cur_min,
            proj_min=cur_min,
            interval_days=interval_days,
            interval_min=interval_min,
            tol_days=tol_days,
            tol_min=tol_min,
            last_date_str=last_date_str,
            last_min=last_min,
        )

        rem_days_val = ev["rem_days"]
        rem_min_val = ev["rem_min_cur"]

        result.append(
            {
                "id": r["id"],
                "task_name": r["task_name"],
                "ref": ref,
                "ref_label": ref_label,
                "interval_days": interval_days if interval_days is not None else "",
                "interval_hm": fmt_hm_input(interval_min) if interval_min is not None else "",
                "tolerance_days": tol_days if r["tolerance_days"] is not None else "",
                "tolerance_hm": fmt_hm_input(tol_min) if r["tolerance_min"] is not None else "",
                "last_date": last_date_str or "",
                "last_date_disp": last_date_str or "-",
                "last_min": last_min if last_min is not None else "",
                "last_hm": fmt_hm(last_min) if last_min is not None else "-",
                "last_hm_input": fmt_hm_input(last_min) if last_min is not None else "",
                "exp_date": ev["exp_date"],
                "exp_hm": ev["exp_hm"],
                "rem_days": rem_days_val if rem_days_val is not None else "-",
                "rem_days_num": rem_days_val,
                "rem_hm": fmt_hm(rem_min_val) if rem_min_val is not None else "-",
                "rem_min_num": rem_min_val,
                "cur_hm": fmt_hm(cur_min),
                "notes": r["notes"] or "",
                "applied_notes": r["applied_notes"] or "",
                "status": ev["status"],
                "tol_suffix": ev.get("tol_suffix") or "",
            }
        )
    result.sort(key=lambda x: x["id"])
    return result


def _format_expiry_status(exp_date_str, exp_hm_str):
    parts = []
    if exp_date_str and exp_date_str != "-":
        parts.append(f"Scad: {fmt_dmy(exp_date_str)}")
    if exp_hm_str and exp_hm_str != "-":
        parts.append(f"Ore: {exp_hm_str}")
    return " / ".join(parts) if parts else "SCADUTA"


def get_work_order_candidates(conn, counters, include_until_date_str=None):
    """
    Raccoglie dinamicamente da SQLite le voci di SCADENZE e Direttive (SB/AD),
    ricalcolando le scadenze rispetto alla data target opzionale (`include_until_date_str`).
    Ogni voce espone `stato_scadenza` con data e/o ore di scadenza.
    """
    ensure_schema(conn)
    tasks = compute_tasks(conn, counters)
    gsbs = get_glasair_sbs(conn, counters)
    esbs = get_engine_sbs(conn, counters)
    eads = get_engine_ads(conn, counters)
    psbs = get_propeller_sbs(conn, counters)
    pads = get_propeller_ads(conn, counters)

    target_d = None
    if include_until_date_str:
        try:
            target_d = datetime.date.fromisoformat(include_until_date_str[:10])
        except ValueError:
            target_d = None

    items = []

    for t in tasks:
        ata_guess = ""
        low_n = (t["task_name"] or "").strip().lower()
        if "cellula" in low_n:
            ata_guess = "53"
        elif "motore" in low_n or "magnete" in low_n or "magete" in low_n or "starter" in low_n or "iniezione" in low_n or "fuel divider" in low_n or "tamponi" in low_n or "governor" in low_n:
            ata_guess = "70"
        elif "elica" in low_n:
            ata_guess = "61"
        elif "freni" in low_n:
            ata_guess = "32-40"
        elif "medical" in low_n:
            ata_guess = "25"
        elif "fire" in low_n:
            ata_guess = "26"
        elif "alternatore" in low_n or "regolatore" in low_n:
            ata_guess = "24"
        elif "autopilota" in low_n:
            ata_guess = "22"

        exp_d_str = t.get("exp_date") or "-"
        exp_h_str = t.get("exp_hm") or "-"
        is_exp = (t["status"] in ("SCADUTA", "IN_TOLLERANZA"))
        if not is_exp and target_d is not None and exp_d_str and exp_d_str != "-":
            try:
                if datetime.date.fromisoformat(exp_d_str[:10]) <= target_d:
                    is_exp = True
            except ValueError:
                pass

        st_label = _format_expiry_status(exp_d_str, exp_h_str)
        items.append({
            "uid": f"scad_{t['id']}",
            "group": "SCADENZE",
            "group_label": "Scadenze Periodiche",
            "ata": ata_guess,
            "code": f"#{t['id']}",
            "title": t["task_name"],
            "action_type": "CHECK / INSPECTION",
            "status": t["status"],
            "exp_date": exp_d_str,
            "exp_hm": exp_h_str,
            "stato_scadenza": st_label,
            "rem_info": f"{t['rem_days']} gg / {t['rem_hm']}" if (t["rem_days"] != "-" or t["rem_hm"] != "-") else "",
            "is_due": is_exp,
        })

    for sb in gsbs:
        exp_d_str = sb.get("expires_date_disp") or "-"
        exp_h_str = sb.get("expires_hm_disp") or "-"
        is_exp = (sb.get("rem_badge") == "SCADUTA")
        if not is_exp and target_d is not None and exp_d_str and exp_d_str != "-":
            try:
                if datetime.date.fromisoformat(exp_d_str[:10]) <= target_d:
                    is_exp = True
            except ValueError:
                pass
        st_label = _format_expiry_status(exp_d_str, exp_h_str)
        items.append({
            "uid": f"gsb_{sb['id']}",
            "group": "GLASAIR_AD_SB",
            "group_label": "Glasair AD / SB",
            "ata": sb.get("ata_disp") if sb.get("ata_disp") != "-" else "",
            "code": f"SB {sb['number']}" if sb.get("number") else "",
            "title": sb.get("title") or "",
            "action_type": "INSPECTION",
            "status": sb.get("rem_badge") or ("N/A" if sb.get("is_excluded") else "APPLICABLE"),
            "exp_date": exp_d_str,
            "exp_hm": exp_h_str,
            "stato_scadenza": st_label,
            "rem_info": f"{sb['rem_days']} gg / {sb['rem_hm']}" if sb.get("rem_badge") else "",
            "is_due": is_exp,
        })

    for sb in esbs:
        exp_d_str = sb.get("expires_date_disp") or "-"
        exp_h_str = sb.get("expires_hm_disp") or "-"
        is_exp = (sb.get("rem_badge") == "SCADUTA")
        if not is_exp and target_d is not None and exp_d_str and exp_d_str != "-":
            try:
                if datetime.date.fromisoformat(exp_d_str[:10]) <= target_d:
                    is_exp = True
            except ValueError:
                pass
        st_label = _format_expiry_status(exp_d_str, exp_h_str)
        items.append({
            "uid": f"esb_{sb['id']}",
            "group": "LYCOMING_AD_SB",
            "group_label": "Lycoming / Engine AD & SB",
            "ata": "70",
            "code": f"SB {sb['number']}" if sb.get("number") else "",
            "title": sb.get("title") or "",
            "action_type": "INSPECTION",
            "status": sb.get("rem_badge") or ("N/A" if sb.get("is_excluded") else "APPLICABLE"),
            "exp_date": exp_d_str,
            "exp_hm": exp_h_str,
            "stato_scadenza": st_label,
            "rem_info": f"{sb['rem_days']} gg / {sb['rem_hm']}" if sb.get("rem_badge") else "",
            "is_due": is_exp,
        })

    for ad in eads:
        rnum = ad.get("num_disp") if ad.get("num_disp") != "-" else (ad.get("easa_disp") if ad.get("easa_disp") != "-" else "")
        exp_d_str = ad.get("expires_date_disp") or "-"
        exp_h_str = ad.get("expires_hm_disp") or "-"
        is_exp = (ad.get("rem_badge") == "SCADUTA")
        if not is_exp and target_d is not None and exp_d_str and exp_d_str != "-":
            try:
                if datetime.date.fromisoformat(exp_d_str[:10]) <= target_d:
                    is_exp = True
            except ValueError:
                pass
        st_label = _format_expiry_status(exp_d_str, exp_h_str)
        items.append({
            "uid": f"ead_{ad['id']}",
            "group": "LYCOMING_AD_SB",
            "group_label": "Lycoming / Engine AD & SB",
            "ata": "70",
            "code": f"AD {rnum}" if rnum else "",
            "title": ad.get("title") or "",
            "action_type": "INSPECTION",
            "status": ad.get("rem_badge") or ("N/A" if ad.get("is_excluded") else "APPLICABLE"),
            "exp_date": exp_d_str,
            "exp_hm": exp_h_str,
            "stato_scadenza": st_label,
            "rem_info": f"{ad['rem_days']} gg / {ad['rem_hm']}" if ad.get("rem_badge") else "",
            "is_due": is_exp,
        })

    for sb in psbs:
        exp_d_str = sb.get("expires_date_disp") or "-"
        exp_h_str = sb.get("expires_hm_disp") or "-"
        is_exp = (sb.get("rem_badge") == "SCADUTA")
        if not is_exp and target_d is not None and exp_d_str and exp_d_str != "-":
            try:
                if datetime.date.fromisoformat(exp_d_str[:10]) <= target_d:
                    is_exp = True
            except ValueError:
                pass
        st_label = _format_expiry_status(exp_d_str, exp_h_str)
        items.append({
            "uid": f"psb_{sb['id']}",
            "group": "PROPELLER_AD_SB",
            "group_label": "Propeller AD & SB",
            "ata": "61",
            "code": f"SB {sb['number']}" if sb.get("number") else "",
            "title": sb.get("title") or "",
            "action_type": "INSPECTION",
            "status": sb.get("rem_badge") or ("N/A" if sb.get("is_excluded") else "APPLICABLE"),
            "exp_date": exp_d_str,
            "exp_hm": exp_h_str,
            "stato_scadenza": st_label,
            "rem_info": f"{sb['rem_days']} gg / {sb['rem_hm']}" if sb.get("rem_badge") else "",
            "is_due": is_exp,
        })

    for ad in pads:
        rnum = ad.get("num_disp") if ad.get("num_disp") != "-" else (ad.get("easa_disp") if ad.get("easa_disp") != "-" else "")
        exp_d_str = ad.get("expires_date_disp") or "-"
        exp_h_str = ad.get("expires_hm_disp") or "-"
        is_exp = (ad.get("rem_badge") == "SCADUTA")
        if not is_exp and target_d is not None and exp_d_str and exp_d_str != "-":
            try:
                if datetime.date.fromisoformat(exp_d_str[:10]) <= target_d:
                    is_exp = True
            except ValueError:
                pass
        st_label = _format_expiry_status(exp_d_str, exp_h_str)
        items.append({
            "uid": f"pad_{ad['id']}",
            "group": "PROPELLER_AD_SB",
            "group_label": "Propeller AD & SB",
            "ata": "61",
            "code": f"AD {rnum}" if rnum else "",
            "title": ad.get("title") or "",
            "action_type": "INSPECTION",
            "status": ad.get("rem_badge") or ("N/A" if ad.get("is_excluded") else "APPLICABLE"),
            "exp_date": exp_d_str,
            "exp_hm": exp_h_str,
            "stato_scadenza": st_label,
            "rem_info": f"{ad['rem_days']} gg / {ad['rem_hm']}" if ad.get("rem_badge") else "",
            "is_due": is_exp,
        })

    return items


HTML_TEMPLATE = """<!doctype html>
<html lang="it">
<head>
  <meta charset="utf-8">
  <title>{{ counters.cfg.registration or 'I-SKRD' }} - Report Scadenze</title>
  <style>
    body { font-family: Arial, sans-serif; margin: 20px; background: #f4f6f8; color: #1f2937; }
    h1 { margin-bottom: 4px; }
    .sub { color: #4b5563; margin-bottom: 14px; }
    .nav { margin-bottom: 18px; display: flex; gap: 8px; flex-wrap: wrap; }
    .nav a { text-decoration: none; padding: 8px 14px; background: #e5e7eb; color: #111827; border-radius: 6px; font-weight: bold; }
    .nav a.active { background: #1d4ed8; color: #fff; }
    .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(175px, 1fr)); gap: 12px; margin-bottom: 20px; }
    .two-col { display: grid; grid-template-columns: repeat(auto-fit, minmax(340px, 1fr)); gap: 16px; }
    .card { background: #fff; padding: 14px; border-radius: 8px; box-shadow: 0 1px 3px rgba(0,0,0,.1); }
    .card .lbl { font-size: 12px; color: #6b7280; text-transform: uppercase; }
    .card .val { font-size: 19px; font-weight: bold; margin-top: 4px; }
    .card .subval { font-size: 12px; color: #4b5563; margin-top: 2px; }
    .section { background: #fff; padding: 16px; border-radius: 8px; box-shadow: 0 1px 3px rgba(0,0,0,.1); margin-bottom: 20px; }
    .box { border: 1px solid #e5e7eb; border-radius: 6px; padding: 12px; background: #fafafa; }
    .box h3 { margin-top: 0; font-size: 15px; border-bottom: 1px solid #e5e7eb; padding-bottom: 6px; }
    .field { margin-bottom: 9px; }
    .field label { display: block; font-size: 12px; color: #374151; font-weight: bold; margin-bottom: 3px; }
    .field input { width: 100%; box-sizing: border-box; padding: 6px 8px; border: 1px solid #cbd5e1; border-radius: 4px; background: #fff; }
    .readonly-note { font-size: 12px; color: #065f46; background: #ecfdf5; padding: 4px 8px; border-radius: 4px; display: inline-block; }
    .form-row { display: flex; flex-wrap: wrap; gap: 8px; align-items: end; }
    .form-col { display: flex; flex-direction: column; }
    .form-col label { font-size: 11px; font-weight: bold; color: #374151; margin-bottom: 2px; }
    table { width: 100%; border-collapse: collapse; font-family: Arial, sans-serif; font-size: 13px; }
    th, td { border-bottom: 1px solid #d1d5db; padding: 7px 8px; text-align: left; }
    th { background: #f8fafc; color: #111827; font-size: 11.5px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.35px; position: sticky; top: 0; z-index: 5; box-shadow: 0 1px 0 #cbd5e1; }
    table:not(.wo-counters-table):not(.wo-ops-table):not(.wo-top-right-tbl):not(#scadenze_main_table):not(#scad_report_table) tbody tr:nth-child(even) { background: #eef5fc; }
    #scadenze_main_table tbody tr.zebra-odd, #scad_report_table tbody tr.zebra-odd { background: #ffffff; }
    #scadenze_main_table tbody tr.zebra-even, #scad_report_table tbody tr.zebra-even { background: #eef5fc; }
    table:not(.wo-counters-table):not(.wo-ops-table):not(.wo-top-right-tbl) tbody tr:hover { background: #e0eefb; }
    table.sticky-two-row { border-collapse: separate; border-spacing: 0; font-family: Arial, sans-serif; font-size: 13px; }
    table.sticky-two-row thead tr:first-child th { top: 0; height: 32px; box-sizing: border-box; z-index: 7; background: #f8fafc; color: #111827; font-size: 11.5px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.4px; border-bottom: 1px solid #cbd5e1; box-shadow: none; }
    table.sticky-two-row thead tr:nth-child(2) th { top: 32px; box-sizing: border-box; z-index: 6; background: #f8fafc; color: #111827; font-size: 11px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.3px; border-bottom: 1px solid #cbd5e1; box-shadow: 0 1px 0 #cbd5e1; }
    table.sticky-two-row tbody tr { background: transparent; }
    table.sticky-two-row tbody tr:nth-child(even) { background: #eef5fc; }
    table.sticky-two-row tbody tr:hover { background: #e0eefb; }
    .dir-flag-val { font-weight: 700; color: #111827; }
    .dir-excl-val { font-weight: 700; color: #111827; }
    .dir-rem-val { font-weight: 700; color: #111827; }
    .badge { padding: 2px 7px; border-radius: 4px; font-size: 11px; font-weight: bold; -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
    .OK, .badge-verde { background: #dcfce7 !important; color: #166534 !important; border: 1px solid #86efac !important; -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
    .IN_SCADENZA, .badge-giallo { background: #fef9c3 !important; color: #854d0e !important; border: 1px solid #fde047 !important; -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
    .IN_TOLLERANZA { background: #ffedd5 !important; color: #9a3412 !important; border: 1px solid #fdba74 !important; -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
    .SCADUTA, .badge-rosso { background: #fee2e2 !important; color: #991b1b !important; border: 1px solid #fca5a5 !important; -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
    input, select, button { padding: 6px 8px; border: 1px solid #cbd5e1; border-radius: 4px; }
    button { background: #1d4ed8; color: #fff; border: none; cursor: pointer; font-weight: bold; padding: 7px 13px; }
    button:hover { background: #1e40af; }
    button.btn-del { background: #dc2626; padding: 4px 8px; font-size: 12px; }
    button.btn-del:hover { background: #b91c1c; }
    .msg { background: #dbeafe; color: #1e3a8a; padding: 10px 14px; border-radius: 6px; margin-bottom: 16px; }
    .err { background: #fee2e2; color: #991b1b; padding: 10px 14px; border-radius: 6px; margin-bottom: 16px; }
    .top-header { display: flex; justify-content: space-between; align-items: flex-start; gap: 12px; }
    .script-badge { font-family: monospace; font-size: 12px; font-weight: bold; color: #374151; background: #e5e7eb; padding: 5px 10px; border-radius: 6px; border: 1px solid #cbd5e1; white-space: nowrap; }
    .print-header { display: none; }
    @page { size: A4 landscape; margin: 10mm; }
    @media print {
      @page { size: A4 landscape; margin: 10mm; }
      * { -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
      body { margin: 0; padding: 6px; background: #fff; color: #000; -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
      .badge, .OK, .badge-verde, .IN_SCADENZA, .badge-giallo, .IN_TOLLERANZA, .SCADUTA, .badge-rosso {
        -webkit-print-color-adjust: exact !important;
        print-color-adjust: exact !important;
      }
      .OK, .badge-verde { background: #dcfce7 !important; color: #166534 !important; border: 1px solid #86efac !important; }
      .IN_SCADENZA, .badge-giallo { background: #fef9c3 !important; color: #854d0e !important; border: 1px solid #fde047 !important; }
      .IN_TOLLERANZA { background: #ffedd5 !important; color: #9a3412 !important; border: 1px solid #fdba74 !important; }
      .SCADUTA, .badge-rosso { background: #fee2e2 !important; color: #991b1b !important; border: 1px solid #fca5a5 !important; }
      .top-header {
        display: flex !important;
        justify-content: space-between;
        align-items: flex-start;
        border-bottom: 2px solid #111827;
        padding-bottom: 10px;
        margin-bottom: 16px;
      }
      .nav, .grid, .msg, .err, .no-print,
      #btn_toggle_batch, #btn_toggle_add, #btn_toggle_check,
      #panel_batch, #panel_add, #panel_check > h3, #panel_check > form, #panel_check > div.no-print,
      #editTaskModal, button, input, select {
        display: none !important;
      }
      #scadenze_toolbar_section {
        box-shadow: none !important;
        border: none !important;
        padding: 0 !important;
        margin: 0 !important;
        background: #fff !important;
      }
      #scadenze_toolbar_section > div:first-child {
        display: none !important;
      }
      #panel_check {
        display: block !important;
        border: none !important;
        margin: 0 !important;
        padding: 0 !important;
      }
      #printable_scadenze_report {
        width: 100%;
        background: #fff !important;
        border: none !important;
        padding: 0 !important;
        margin: 0 !important;
        box-shadow: none !important;
      }
      .print-header {
        display: block !important;
        background: #f8fafc;
        border: 1px solid #cbd5e1;
        border-radius: 6px;
        padding: 8px 12px;
        margin-bottom: 12px;
      }
      .print-header h2 { margin: 0 0 3px 0; font-size: 15px; }
      .print-header .pmeta { font-size: 12px; color: #374151; }
      #printable_sb_section, #printable_eng_sb_section, #printable_eng_ad_section, #printable_prop_sb_section, #printable_prop_ad_section {
        box-shadow: none !important; border: none !important; padding: 0 !important; margin: 0 !important;
      }
      #printable_sb_section .scroll, #printable_eng_sb_section .scroll, #printable_eng_ad_section .scroll, #printable_prop_sb_section .scroll, #printable_prop_ad_section .scroll {
        max-height: none !important; overflow: visible !important;
      }
      #wo_printable_sheet { box-shadow: none !important; border: none !important; padding: 0 !important; margin: 0 !important; }
      .section, .scroll, .wo-sheet { overflow: visible !important; max-height: none !important; }
      table { page-break-inside: auto !important; break-inside: auto !important; }
      thead { display: table-header-group !important; }
      thead th { position: static !important; top: auto !important; box-shadow: none !important; }
      tr, thead tr, tbody tr { page-break-inside: avoid !important; break-inside: avoid !important; }
    }
    .scroll { max-height: 380px; overflow-y: auto; }
    .wo-sheet { background: #fff; border: 1px solid #4b5563; padding: 18px 22px; color: #000; font-family: Arial, sans-serif; }
    .wo-top-grid { display: grid; grid-template-columns: 150px 1fr 220px; align-items: stretch; border: 1px solid #1E3A5F; margin-bottom: 10px; }
    .wo-top-left { border-right: 1px solid #1E3A5F; padding: 8px 10px; display: flex; flex-direction: column; justify-content: center; align-items: center; text-align: center; background: #13294B; color: #fff; }
    .wo-top-left .wo-ac-type { font-size: 15px; font-weight: 700; line-height: 1.25; }
    .wo-top-left .wo-ac-reg { font-size: 12.5px; font-weight: 700; margin-top: 4px; color: #BFDBFE; }
    .wo-top-mid { border-right: 1px solid #1E3A5F; padding: 6px 10px; text-align: center; display: flex; flex-direction: column; justify-content: center; background: #EBF3FA; }
    .wo-top-mid .wo-doc-title { font-size: 14.5px; font-weight: 700; letter-spacing: 0.5px; color: #13294B; }
    .wo-top-mid .wo-pilot-box { border-top: 1px solid #1E3A5F; margin-top: 6px; padding-top: 4px; text-align: center; }
    .wo-top-mid .wo-pilot-lbl { font-size: 8px; font-weight: 700; color: #475569; text-align: center; }
    .wo-top-mid .wo-pilot-name { font-size: 10.5px; font-weight: 700; margin-top: 2px; text-align: center; }
    .wo-top-right-tbl { width: 100%; height: 100%; border-collapse: collapse; }
    .wo-top-right-tbl td { border: 1px solid #1E3A5F; padding: 4px 8px; text-align: center; vertical-align: middle; font-size: 9.5px; }
    .wo-top-right-tbl tr:first-child td { border-top: none; }
    .wo-top-right-tbl tr:last-child td { border-bottom: none; }
    .wo-top-right-tbl td:first-child { border-left: none; font-weight: 700; font-size: 9px; background: #DBEAFE; color: #13294B; width: 72px; text-align: center; vertical-align: middle; }
    .wo-top-right-tbl td:last-child { border-right: none; text-align: center; vertical-align: middle; }
    .wo-counters-table { width: 100%; border-collapse: collapse; margin-bottom: 12px; font-family: Arial, sans-serif; }
    .wo-counters-table th, .wo-counters-table td { border: 1px solid #1E3A5F; padding: 6px 7px; vertical-align: middle; text-align: center; }
    .wo-counters-table th { background: #13294B; color: #fff; font-size: 10.5px; font-weight: 700; text-transform: uppercase; text-align: center; vertical-align: middle; position: static; box-shadow: none; }
    .wo-counters-table td { font-size: 9px; text-align: center; vertical-align: middle; }
    .wo-ops-table { width: 100%; border-collapse: collapse; font-family: Arial, sans-serif; }
    .wo-ops-table th, .wo-ops-table td { border: 1px solid #1E3A5F; padding: 6px 8px; vertical-align: middle; }
    .wo-ops-table th { background: #13294B; color: #fff; font-size: 10.5px; font-weight: 700; text-transform: uppercase; text-align: center; vertical-align: middle; position: static; box-shadow: none; }
    .wo-ops-table td { font-size: 9px; text-align: center; vertical-align: middle; }
    .wo-ops-table td.wo-desc-cell { text-align: left !important; vertical-align: middle; font-size: 9.5px; }
    .wo-group-row td { font-weight: 700; text-transform: uppercase; font-size: 10px; background: #DBEAFE; color: #13294B; vertical-align: middle; }
    .wo-banner-row td { font-weight: 700; text-transform: uppercase; font-size: 10px; background: #EBF3FA; color: #13294B; vertical-align: middle; }
    .wo-footer-sign { margin-top: 14px; display: flex; justify-content: space-between; align-items: center; text-align: center; font-size: 9.5px; font-weight: 700; }
  </style>
</head>
<body>
  <div class="top-header">
    <div>
      <h1>{{ counters.cfg.registration }} — {{ counters.cfg.aircraft_type }}</h1>
      <div class="sub">Motore: {{ counters.cfg.engine_model }} (S/N {{ counters.cfg.engine_serial }}) | Elica: {{ counters.cfg.prop_model }} | Oggi: {{ fmt_dmy(today) }}</div>
    </div>
    <div class="script-badge">{{ script_name }}</div>
  </div>

  {% if mode == 'camo' %}
  <div class="nav">
    <a href="{{ url_for('index', mode='menu') }}" style="background:#111827;color:#fff;">← Menu Iniziale</a>
    <a href="{{ url_for('index', mode='camo', tab='general') }}" class="{{ 'active' if tab == 'general' else '' }}">GENERAL</a>
    <a href="{{ url_for('index', mode='camo', tab='logbook') }}" class="{{ 'active' if tab == 'logbook' else '' }}">aircraft logbook</a>
    <a href="{{ url_for('index', mode='camo', tab='scadenze') }}" class="{{ 'active' if tab == 'scadenze' else '' }}">SCADENZE</a>
    <a href="{{ url_for('index', mode='camo', tab='glasair_sb') }}" class="{{ 'active' if tab == 'glasair_sb' else '' }}">Glasair SB</a>
    <a href="{{ url_for('index', mode='camo', tab='engine_sb') }}" class="{{ 'active' if tab == 'engine_sb' else '' }}">ENGINE SB</a>
    <a href="{{ url_for('index', mode='camo', tab='engine_ad') }}" class="{{ 'active' if tab == 'engine_ad' else '' }}">ENGINE AD</a>
    <a href="{{ url_for('index', mode='camo', tab='propeller_sb') }}" class="{{ 'active' if tab == 'propeller_sb' else '' }}">PROPELLER SB</a>
    <a href="{{ url_for('index', mode='camo', tab='propeller_ad') }}" class="{{ 'active' if tab == 'propeller_ad' else '' }}">PROPELLER AD</a>
    <a href="{{ url_for('index', mode='camo', tab='work_order') }}" class="{{ 'active' if tab == 'work_order' else '' }}">WORK ORDER</a>
  </div>
  {% elif mode == 'pm' %}
  <div class="nav">
    <a href="{{ url_for('index', mode='menu') }}" style="background:#111827;color:#fff;">← Menu Iniziale</a>
    <a href="{{ url_for('index', mode='pm', tab='preventive_maintenance') }}" class="{{ 'active' if tab == 'preventive_maintenance' else '' }}">AGGIORNAMENTO DB</a>
    <a href="{{ url_for('index', mode='pm', tab='pm_cht') }}" class="{{ 'active' if tab == 'pm_cht' else '' }}">CHT</a>
    <a href="{{ url_for('index', mode='pm', tab='pm_egt') }}" class="{{ 'active' if tab == 'pm_egt' else '' }}">EGT</a>
    <a href="{{ url_for('index', mode='pm', tab='pm_power') }}" class="{{ 'active' if tab == 'pm_power' else '' }}">RPM / MAP / FF</a>
    <a href="{{ url_for('index', mode='pm', tab='pm_oil_sys') }}" class="{{ 'active' if tab == 'pm_oil_sys' else '' }}">OP / OT</a>
    <a href="{{ url_for('index', mode='pm', tab='pm_elec') }}" class="{{ 'active' if tab == 'pm_elec' else '' }}">ELETTRICO</a>
    <a href="{{ url_for('index', mode='pm', tab='pm_oil_lab') }}" class="{{ 'active' if tab == 'pm_oil_lab' else '' }}">ANALISI OLIO</a>
    <a href="{{ url_for('index', mode='pm', tab='pm_comp') }}" class="{{ 'active' if tab == 'pm_comp' else '' }}">COMPRESSIONE</a>
  </div>
  {% elif mode == 'docs' %}
  <div class="nav">
    <a href="{{ url_for('index', mode='menu') }}" style="background:#111827;color:#fff;">← Menu Iniziale</a>
    <a href="{{ url_for('index', mode='docs', tab='overview') }}" class="active">DOCUMENTI</a>
  </div>
  {% endif %}

  {% if msg %}<div class="msg">{{ msg }}</div>{% endif %}
  {% if err %}<div class="err">{{ err }}</div>{% endif %}

  {% if mode == 'menu' %}
  <div class="section" style="max-width:1060px;margin:28px auto;padding:28px;">
    <h2 style="margin-top:0;font-size:20px;text-align:center;color:#111827;">Menu Iniziale</h2>
    <p style="text-align:center;color:#4b5563;margin-bottom:24px;">Seleziona l'area da aprire per <strong>{{ counters.cfg.registration }}</strong> ({{ counters.cfg.aircraft_type }}):</p>
    <div style="display:grid;grid-template-columns:repeat(auto-fit, minmax(280px, 1fr));gap:20px;">
      <a href="{{ url_for('index', mode='camo', tab='logbook') }}" style="text-decoration:none;color:inherit;">
        <div class="box" style="background:#fff;border:2px solid #1d4ed8;padding:24px;border-radius:10px;cursor:pointer;height:100%;box-sizing:border-box;">
          <div style="font-size:12px;font-weight:bold;color:#1d4ed8;text-transform:uppercase;letter-spacing:0.5px;">Navigabilità Continua</div>
          <h3 style="font-size:22px;margin:8px 0 10px 0;border:none;padding:0;color:#111827;">CAMO</h3>
          <p style="margin:0;font-size:13.5px;color:#374151;line-height:1.45;">
            Apre tutte le schede CAMO: General, Aircraft Logbook, Scadenze, Glasair SB, Engine SB/AD, Propeller SB/AD e Work Order.
          </p>
        </div>
      </a>
      <a href="{{ url_for('index', mode='pm', tab='preventive_maintenance') }}" style="text-decoration:none;color:inherit;">
        <div class="box" style="background:#fff;border:2px solid #0f766e;padding:24px;border-radius:10px;cursor:pointer;height:100%;box-sizing:border-box;">
          <div style="font-size:12px;font-weight:bold;color:#0f766e;text-transform:uppercase;letter-spacing:0.5px;">Condition-Based &amp; Trend Monitoring</div>
          <h3 style="font-size:22px;margin:8px 0 10px 0;border:none;padding:0;color:#111827;">PREVENTIVE MAINTENANCE</h3>
          <p style="margin:0;font-size:13.5px;color:#374151;line-height:1.45;">
            Apre la pagina dedicata alla manutenzione preventiva e su condizione (CBM), telemetria &amp; baseline, analisi olio/filtro e ispezioni mirate.
          </p>
        </div>
      </a>
      <a href="{{ url_for('index', mode='docs', tab='overview') }}" style="text-decoration:none;color:inherit;">
        <div class="box" style="background:#fff;border:2px solid #7c3aed;padding:24px;border-radius:10px;cursor:pointer;height:100%;box-sizing:border-box;">
          <div style="font-size:12px;font-weight:bold;color:#7c3aed;text-transform:uppercase;letter-spacing:0.5px;">Archivio &amp; Manuali</div>
          <h3 style="font-size:22px;margin:8px 0 10px 0;border:none;padding:0;color:#111827;">DOCUMENTI</h3>
          <p style="margin:0;font-size:13.5px;color:#374151;line-height:1.45;">
            Apre l'archivio documenti e collegamenti rapidi ai file su QNAP e risorse esterne.
          </p>
        </div>
      </a>
    </div>
  </div>
  {% else %}
  <div class="grid">
    <div class="card"><div class="lbl">Voli / Atterraggi</div><div class="val">{{ counters.flights_count }} / {{ counters.landings }}</div></div>
    <div class="card"><div class="lbl">Cellula TTSN</div><div class="val">{{ fmt_hm(counters.airframe_min) }}</div></div>
    <div class="card"><div class="lbl">Elica TSOH</div><div class="val">{{ fmt_hm(counters.prop_tsoh_min) }}</div></div>
    <div class="card"><div class="lbl">Motore TSOH / TOSN</div><div class="val">{{ fmt_hm(counters.engine_tsoh_min) }}</div><div class="subval">TOSN: {{ fmt_hm(counters.engine_tosn_min) }}</div></div>
    <div class="card"><div class="lbl">Carb. Totale / Media</div><div class="val">{{ "%.1f"|format(counters.fuel_used_tot) }} L</div><div class="subval">Media: {{ "%.1f"|format(counters.avg_fuel_lh) }} L/h</div><div class="subval" style="color:#991b1b;font-weight:bold;">Dati non attendibili per mancanza di dati</div></div>
    <div class="card"><div class="lbl">Olio Totale / Media</div><div class="val">{{ "%.2f"|format(counters.oil_used_tot) }} qt</div><div class="subval">Media: {{ "%.2f"|format(counters.avg_oil_qth) }} qt/h</div><div class="subval" style="color:#991b1b;font-weight:bold;">Dati non attendibili per mancanza di dati</div></div>
  </div>

  {% if tab == 'logbook' %}
  <div class="section">
    <h2>Nuovo Volo (Inserimento Manuale)</h2>
    <form method="post" action="{{ url_for('add_flight') }}" class="form-row">
      <div class="form-col"><label>Data</label><input type="date" name="flight_date" value="{{ today }}" required></div>
      <div class="form-col"><label>Da (ICAO)</label><input type="text" name="from_icao" placeholder="LIFM" size="6"></div>
      <div class="form-col"><label>T/O (hh:mm)</label><input type="text" name="to_time" placeholder="09:30" size="6"></div>
      <div class="form-col"><label>A (ICAO)</label><input type="text" name="to_icao" placeholder="LILM" size="6"></div>
      <div class="form-col"><label>LND (hh:mm)</label><input type="text" name="lnd_time" placeholder="10:45" size="6"></div>
      <div class="form-col"><label>Pilota</label><input type="text" name="pilot" value="DTV" size="5"></div>
      <div class="form-col"><label>Durata (h:mm)*</label><input type="text" name="flight_hm" placeholder="1:15" size="7"></div>
      <div class="form-col"><label>LND</label><input type="number" name="landings" value="1" min="0" style="width:62px"></div>
      <div class="form-col"><label>Carb. usato (L)</label><input type="number" step="0.1" name="fuel_used" placeholder="0.0" style="width:82px"></div>
      <div class="form-col"><label>Olio usato (qt)</label><input type="number" step="0.01" name="oil_used" placeholder="0.00" style="width:82px"></div>
      <div class="form-col"><label>Note</label><input type="text" name="notes" placeholder="Note volo" size="18"></div>
      <div class="form-col"><button type="submit">Salva Volo</button></div>
    </form>
    <div style="font-size:11px;color:#6b7280;margin-top:6px;">* Se inserisci T/O e LND e lasci vuota la Durata, la durata viene calcolata in automatico.</div>

    <h3 style="margin-top:18px;">Importa CSV Garmin G3X</h3>
    <form method="post" action="{{ url_for('import_g3x') }}" enctype="multipart/form-data" class="form-row">
      <div class="form-col"><label>File CSV G3X</label><input type="file" name="g3x_csv" accept=".csv" required></div>
      <div class="form-col"><button type="submit">Importa CSV G3X</button></div>
    </form>
  </div>

  <div class="section">
    <h2>Registro Voli ({{ flights|length }} mostrati)</h2>
    <div class="scroll">
      <table>
        <thead>
          <tr>
            <th>Data</th><th>Da</th><th>T/O</th><th>A</th><th>LND</th><th>Pilota</th>
            <th>Durata</th><th>Running</th><th>LND</th><th>Carb. (L)</th><th>L/h</th><th>Olio (qt)</th><th>Note</th><th></th>
          </tr>
        </thead>
        <tbody>
          {% for f in flights %}
          <tr>
            <td>{{ fmt_dmy(f.flight_date) }}</td>
            <td>{{ f.from_icao or '-' }}</td>
            <td>{{ fmt_hhmm(f.to_time) }}</td>
            <td>{{ f.to_icao or '-' }}</td>
            <td>{{ fmt_hhmm(f.lnd_time) }}</td>
            <td>{{ f.pilot or '-' }}</td>
            <td><strong>{{ fmt_hm(f.flight_min) }}</strong></td>
            <td>{{ fmt_hm(f.running_min) }}</td>
            <td>{{ f.landings }}</td>
            <td>{{ "%.1f"|format(f.fuel_used) if f.fuel_used is not none else '-' }}</td>
            <td>{{ "%.1f"|format(f.fuel_lh) if f.fuel_lh is not none else '-' }}</td>
            <td>{{ "%.2f"|format(f.oil_used) if f.oil_used is not none else '-' }}</td>
            <td>{{ f.notes or '-' }}</td>
            <td>
              <form method="post" action="{{ url_for('delete_flight', flight_id=f.id) }}" onsubmit="return confirm('Eliminare questo volo?');" style="display:inline;">
                <button type="submit" class="btn-del">X</button>
              </form>
            </td>
          </tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  {% elif tab == 'general' %}
  <div class="section">
    <h2>Maschera GENERAL — Dati Velivolo, Proprietario, Motore ed Elica</h2>
    <form method="post" action="{{ url_for('save_general') }}">
      <div class="two-col">
        <div class="box">
          <h3>Airframe</h3>
          <div class="field"><label>Type</label><input type="text" name="aircraft_type" value="{{ counters.cfg.aircraft_type or '' }}"></div>
          <div class="field"><label>Registration</label><input type="text" name="registration" value="{{ counters.cfg.registration or '' }}"></div>
          <div class="field"><label>KIT Delivery Date</label><input type="date" name="kit_delivery_date" value="{{ counters.cfg.kit_delivery_date or '' }}"></div>
          <div class="field"><label>KIT Number</label><input type="text" name="kit_number" value="{{ counters.cfg.kit_number or '' }}"></div>
          <div class="field"><label>TTSN (calcolato da Logbook)</label><span class="readonly-note">{{ fmt_hm(counters.airframe_min) }}</span></div>
        </div>

        <div class="box">
          <h3>Owner / Builder</h3>
          <div class="field"><label>Name</label><input type="text" name="owner_name" value="{{ counters.cfg.owner_name or '' }}"></div>
          <div class="field"><label>Address</label><input type="text" name="owner_address" value="{{ counters.cfg.owner_address or '' }}"></div>
          <div class="field"><label>Email</label><input type="email" name="owner_email" value="{{ counters.cfg.owner_email or '' }}"></div>
          <div class="field"><label>Phone</label><input type="text" name="owner_phone" value="{{ counters.cfg.owner_phone or '' }}"></div>
        </div>

        <div class="box">
          <h3>Engine &amp; Offset Contatori</h3>
          <div class="field"><label>Make</label><input type="text" name="engine_make" value="{{ counters.cfg.engine_make or '' }}"></div>
          <div class="field"><label>Model</label><input type="text" name="engine_model" value="{{ counters.cfg.engine_model or '' }}"></div>
          <div class="field"><label>Serial</label><input type="text" name="engine_serial" value="{{ counters.cfg.engine_serial or '' }}"></div>
          <div class="field"><label>TCDS</label><input type="text" name="engine_tcds" value="{{ counters.cfg.engine_tcds or '' }}"></div>
          <div class="field"><label>Building Year</label><input type="text" name="building_year" value="{{ counters.cfg.building_year or '' }}"></div>
          <div class="field"><label>Last O/H Date</label><input type="date" name="engine_last_oh_date" value="{{ counters.cfg.engine_last_oh_date or '' }}"></div>
          <div class="field"><label>Installation Date</label><input type="date" name="engine_install_date" value="{{ counters.cfg.engine_install_date or '' }}"></div>
          <div class="field"><label>Total HRS Since New @Install (offset h:mm)</label><input type="text" name="engine_tsn_offset_hm" value="{{ fmt_hm_input(counters.cfg.engine_tsn_offset_min) }}"></div>
          <div class="field"><label>Hrs at Installation / Offset TSOH (offset h:mm)</label><input type="text" name="engine_tsoh_offset_hm" value="{{ fmt_hm_input(counters.cfg.engine_tsoh_offset_min) }}"></div>
          <div class="field"><label>TOSN / TSOH Attuali</label><span class="readonly-note">TOSN: {{ fmt_hm(counters.engine_tosn_min) }} | TSOH: {{ fmt_hm(counters.engine_tsoh_min) }}</span></div>
        </div>

        <div class="box">
          <h3>Propeller &amp; Offset Contatori</h3>
          <div class="field"><label>Make</label><input type="text" name="prop_make" value="{{ counters.cfg.prop_make or '' }}"></div>
          <div class="field"><label>Model</label><input type="text" name="prop_model" value="{{ counters.cfg.prop_model or '' }}"></div>
          <div class="field"><label>Serial</label><input type="text" name="prop_serial" value="{{ counters.cfg.prop_serial or '' }}"></div>
          <div class="field"><label>Blade 1</label><input type="text" name="prop_blade1" value="{{ counters.cfg.prop_blade1 or '' }}"></div>
          <div class="field"><label>Blade 2</label><input type="text" name="prop_blade2" value="{{ counters.cfg.prop_blade2 or '' }}"></div>
          <div class="field"><label>Last O/H Date</label><input type="date" name="prop_last_oh_date" value="{{ counters.cfg.prop_last_oh_date or '' }}"></div>
          <div class="field"><label>Installation Date</label><input type="date" name="prop_install_date" value="{{ counters.cfg.prop_install_date or '' }}"></div>
          <div class="field"><label>Offset TSOH Elica (h:mm)</label><input type="text" name="prop_tsoh_offset_hm" value="{{ fmt_hm_input(counters.cfg.prop_tsoh_offset_min) }}"></div>
          <div class="field"><label>TSOH Elica Attuale</label><span class="readonly-note">{{ fmt_hm(counters.prop_tsoh_min) }}</span></div>
        </div>
      </div>
      <div style="margin-top: 14px;">
        <button type="submit">Salva Modifiche GENERAL</button>
      </div>
    </form>
  </div>

  {% elif tab == 'scadenze' %}
  <div id="scadenze_toolbar_section" class="section" style="padding:12px 16px;">
    <div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center;">
      <button type="button" id="btn_toggle_batch" onclick="togglePanel('panel_batch')" style="background:#1d4ed8;">+ Registra Esecuzione Multipla / Applied</button>
      <button type="button" id="btn_toggle_add" onclick="togglePanel('panel_add')" style="background:#0f766e;">+ Aggiungi Nuova Voce di Scadenza</button>
      <button type="button" id="btn_toggle_check" onclick="togglePanel('panel_check')" style="background:#7c3aed;">Controllo scadenze</button>
    </div>

    <div id="panel_batch" style="display:none;margin-top:14px;padding-top:14px;border-top:1px solid #e5e7eb;">
      <h3 style="margin-top:0;">Registra Esecuzione Multipla / Applied (Più Manutenzioni in una Volta)</h3>
      <form method="post" action="{{ url_for('apply_tasks_batch') }}">
      <div class="form-row" style="margin-bottom:12px;">
        <div class="form-col"><label>Applied Date (comune)</label><input type="date" name="applied_date" value="{{ today }}" required></div>
        <div class="form-col"><label>Applied Contatore (h:mm comune)</label><input type="text" name="applied_hm" id="batch_apply_hm" value="{{ fmt_hm_input(counters.engine_tsoh_min) }}" required size="11"></div>
        <div class="form-col">
          <label>Precompila Ore da Rif.</label>
          <select id="batch_ref_preset" onchange="applyPresetCounter()">
            <option value="tsoh" data-hm="{{ fmt_hm_input(counters.engine_tsoh_min) }}" selected>Motore TSOH ({{ fmt_hm(counters.engine_tsoh_min) }})</option>
            <option value="airframe" data-hm="{{ fmt_hm_input(counters.airframe_min) }}">Cellula TTSN ({{ fmt_hm(counters.airframe_min) }})</option>
            <option value="prop" data-hm="{{ fmt_hm_input(counters.prop_tsoh_min) }}">Elica TSOH ({{ fmt_hm(counters.prop_tsoh_min) }})</option>
            <option value="tosn" data-hm="{{ fmt_hm_input(counters.engine_tosn_min) }}">Motore TOSN ({{ fmt_hm(counters.engine_tosn_min) }})</option>
          </select>
        </div>
        <div class="form-col"><label>Nota Esecuzione / WO (comune)</label><input type="text" name="applied_notes" placeholder="Es. Ispezione annuale / tagliando, WO 12/2026" size="30"></div>
        <div class="form-col">
          <label style="display:flex;align-items:center;gap:5px;cursor:pointer;font-size:12px;">
            <input type="checkbox" name="use_per_task_ref" value="1" checked>
            <span>Usa contatore proprio di ogni voce (es. Motore TOSN/TSOH)</span>
          </label>
        </div>
        <div class="form-col"><button type="submit">Applica alle Selezionate</button></div>
      </div>

      <div style="display:flex;gap:8px;align-items:center;margin-bottom:8px;flex-wrap:wrap;">
        <span style="font-size:12px;font-weight:bold;color:#374151;">Seleziona le manutenzioni eseguite:</span>
        <button type="button" onclick="toggleAllBatch(true)" style="padding:4px 10px;font-size:12px;background:#4b5563;">Seleziona tutte</button>
        <button type="button" onclick="toggleAllBatch(false)" style="padding:4px 10px;font-size:12px;background:#6b7280;">Deseleziona</button>
        <span id="batch_sel_count" style="font-size:12px;color:#1d4ed8;font-weight:bold;">0 selezionate</span>
      </div>

      <div style="max-height:220px;overflow-y:auto;border:1px solid #e5e7eb;border-radius:6px;padding:8px;background:#fafafa;">
        {% for t in tasks %}
        <label style="display:flex;align-items:center;gap:8px;padding:4px 6px;border-bottom:1px solid #f1f5f9;font-size:13px;cursor:pointer;">
          <input type="checkbox" class="batch-task-cb" name="task_ids" value="{{ t.id }}" onchange="updateBatchCount()">
          <span><strong>#{{ t.id }}</strong> — {{ t.task_name }} <span style="color:#6b7280;">({{ t.ref_label }} | Scad: {{ fmt_dmy(t.exp_date) }} / {{ t.exp_hm }})</span></span>
        </label>
        {% endfor %}
      </div>
    </form>
    </div>

    <div id="panel_add" style="display:none;margin-top:14px;padding-top:14px;border-top:1px solid #e5e7eb;">
      <h3 style="margin-top:0;">Aggiungi Nuova Voce di Scadenza</h3>
      <form method="post" action="{{ url_for('add_task') }}" class="form-row">
      <div class="form-col"><label>Nome Ispezione / Voce</label><input type="text" name="task_name" placeholder="Es. 50h Magneto Check" required size="24"></div>
      <div class="form-col">
        <label>Contatore Rif.</label>
        <select name="counter_ref">
          <option value="airframe">Cellula (TTSN)</option>
          <option value="engine" selected>Motore (TOSN)</option>
          <option value="engine_tsoh">Motore (TSOH)</option>
          <option value="propeller">Elica (TSOH)</option>
        </select>
      </div>
      <div class="form-col"><label>Intervallo (gg)</label><input type="number" name="interval_days" placeholder="365" min="0" style="width:82px"></div>
      <div class="form-col"><label>Intervallo (h:mm)</label><input type="text" name="interval_hm" placeholder="100:00" size="8"></div>
      <div class="form-col"><label>Toll. (gg)</label><input type="number" name="tolerance_days" placeholder="0" min="0" style="width:68px"></div>
      <div class="form-col"><label>Toll. (h:mm)</label><input type="text" name="tolerance_hm" placeholder="0:00" size="7"></div>
      <div class="form-col"><label>Applied Date</label><input type="date" name="last_date"></div>
      <div class="form-col"><label>Applied Contatore (h:mm)</label><input type="text" name="last_hm" placeholder="0:00" size="9"></div>
      <div class="form-col"><label>Note</label><input type="text" name="notes" placeholder="Note" size="18"></div>
      <div class="form-col"><button type="submit">Aggiungi</button></div>
    </form>
    </div>

    <div id="panel_check" style="display:{{ 'block' if check_report else 'none' }};margin-top:14px;padding-top:14px;border-top:1px solid #e5e7eb;">
      <h3 class="no-print" style="margin-top:0;">Controllo scadenze</h3>
      <form method="post" action="{{ url_for('check_scadenze') }}" class="form-row no-print">
        <div class="form-col"><label>Data controllo</label><input type="date" name="check_date" value="{{ check_params.check_date if check_params else '2026-12-22' }}"></div>
        <div class="form-col"><label>Ore Volo Previste da Aggiungere (h:mm)</label><input type="text" name="add_flight_hm" placeholder="Es. 25:00" value="{{ check_params.add_flight_hm if check_params else '' }}" size="14"></div>
        <div class="form-col"><label>Oppure Ore Contatore Assolute (h:mm)</label><input type="text" name="abs_counter_hm" placeholder="Opzionale" value="{{ check_params.abs_counter_hm if check_params else '' }}" size="14"></div>
        <div class="form-col"><button type="submit" style="background:#7c3aed;">Genera Report</button></div>
      </form>
      <div class="no-print" style="font-size:11px;color:#6b7280;margin-top:6px;">Puoi inserire solo la <strong>Data controllo</strong>, solo le <strong>Ore</strong> (aggiuntive al contatore attuale o assolute), oppure entrambe.</div>

      {% if check_report is not none %}
      <div id="printable_scadenze_report" style="margin-top:14px;padding:12px;border:1px solid #ddd6fe;background:#faf5ff;border-radius:6px;">
        <div class="print-header">
          <h2>{{ counters.cfg.registration }} — {{ counters.cfg.aircraft_type }} | Controllo scadenze</h2>
          <div class="pmeta">
            Motore: {{ counters.cfg.engine_model }} (S/N {{ counters.cfg.engine_serial }}) | Elica: {{ counters.cfg.prop_model }}<br>
            Data controllo: <strong>{{ fmt_dmy(check_report.ref_date) }}</strong> | Ore aggiuntive: <strong>{{ check_report.add_hm_disp }}</strong> {{ '| Contatore assoluto: ' + check_report.abs_hm_disp if check_report.has_abs else '' }} | Generato il {{ today }} ({{ script_name }})
          </div>
        </div>
        <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;margin-bottom:10px;">
          <div style="color:#1e3a8a;font-weight:bold;font-size:13.5px;-webkit-print-color-adjust:exact;print-color-adjust:exact;">
            <strong>Report al {{ fmt_dmy(check_report.ref_date) }} | Ore aggiuntive: {{ check_report.add_hm_disp }}{{ ' | Contatore assoluto: ' + check_report.abs_hm_disp if check_report.has_abs else '' }}</strong>
          </div>
          <div style="display:flex;gap:8px;align-items:center;">
            <span class="badge {{ 'SCADUTA' if check_report.due_items|length > 0 else 'OK' }}">{{ check_report.due_items|length }} voci scadute o in scadenza</span>
            <button type="button" onclick="window.print()" style="background:#374151;padding:5px 11px;font-size:12px;">Stampa / Salva PDF</button>
          </div>
        </div>

        <div id="scad_rep_filter_info" style="font-size:12px;color:#5b21b6;font-weight:bold;margin-bottom:8px;"></div>
        {% if check_report.due_items|length > 0 %}
        <table id="scad_report_table">
          <thead>
            <tr>
              <th>Ispezione / Voce</th><th>Rif.</th><th>Contatore Prev.</th>
              <th>Scad. Data</th><th>Scad. Ora</th><th>Giorni Res.</th><th>Ore Res.</th><th>Stato</th>
            </tr>
          </thead>
          <tbody>
            {% for item in check_report.due_items %}
            {% set ir_low = (item.ref or '')|lower %}
            {% set in_low = (item.task_name or '')|lower %}
            {% set igrp_code = 'MOTORE' if (ir_low in ('engine', 'engine_tsoh') or 'motore' in in_low) else ('ELICA' if (ir_low == 'propeller' or 'elica' in in_low) else 'CELLULA') %}
            <tr class="scad-rep-row"
                data-id="{{ item.id }}"
                data-group="{{ igrp_code }}"
                data-name="{{ (item.task_name or '')|lower }}"
                data-rem-days="{{ item.rem_days_num if item.rem_days_num is not none else 999999 }}"
                data-rem-days-desc="{{ item.rem_days_num if item.rem_days_num is not none else -999999 }}"
                data-rem-min="{{ item.rem_min_num if item.rem_min_num is not none else 999999999 }}"
                data-rem-min-desc="{{ item.rem_min_num if item.rem_min_num is not none else -999999999 }}">
              <td><strong>{{ item.task_name }}</strong></td>
              <td>{{ item.ref_label }}</td>
              <td>{{ item.proj_hm }}</td>
              <td>{{ fmt_dmy(item.exp_date) }}</td>
              <td>{{ item.exp_hm }}</td>
              <td><strong>{{ item.rem_days }}</strong></td>
              <td><strong>{{ item.rem_hm }}</strong></td>
              <td><span class="badge {{ item.status }}">{{ "IN SCADENZA" if item.status == "IN_SCADENZA" else ("IN TOLLERANZA" if item.status == "IN_TOLLERANZA" else item.status) }}{{ item.tol_suffix if item.status != "OK" else "" }}</span></td>
            </tr>
            {% endfor %}
          </tbody>
        </table>
        {% else %}
        <div style="padding:10px;background:#dcfce7;color:#166534;border-radius:4px;font-weight:bold;">Nessuna manutenzione scaduta o in scadenza nelle condizioni impostate.</div>
        {% endif %}
      </div>
      {% endif %}
    </div>

  </div>

  <div class="section no-print">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:10px;margin-bottom:10px;">
      <h2 style="margin:0;">Elenco Scadenze (<span id="scad_visible_count">{{ tasks|length }}</span> di {{ tasks|length }} voci)</h2>
      <div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center;">
        <label for="scad_group_filter" style="font-size:12px;font-weight:bold;color:#374151;">Filtro gruppo:</label>
        <select id="scad_group_filter" onchange="filterAndSortScadenze()">
          <option value="ALL" selected>Tutte le scadenze</option>
          <option value="MOTORE">Solo Motore</option>
          <option value="ELICA">Solo Elica</option>
          <option value="CELLULA">Solo Cellula</option>
        </select>
        <label for="scad_sort_order" style="font-size:12px;font-weight:bold;color:#374151;">Ordina:</label>
        <select id="scad_sort_order" onchange="filterAndSortScadenze()">
          <option value="group_name" selected>Gruppo (Motore, Elica, Cellula)</option>
          <option value="name_asc">Voce (A → Z)</option>
          <option value="rem_days_asc">Giorni residui (crescente)</option>
          <option value="rem_days_desc">Giorni residui (decrescente)</option>
          <option value="rem_min_asc">Ore residue (crescente)</option>
          <option value="rem_min_desc">Ore residue (decrescente)</option>
        </select>
      </div>
    </div>
    <div class="scroll" style="max-height:520px;">
      <table id="scadenze_main_table">
        <thead>
          <tr>
            <th>Ispezione / Voce</th><th>Rif.</th><th>Intervallo</th><th>Tolleranza</th>
            <th>Applied Data</th><th>Applied Ora</th><th>Scad. Data</th><th>Scad. Ora</th>
            <th>Giorni Res.</th><th>Ore Res.</th><th>Stato</th><th>Azioni</th>
          </tr>
        </thead>
        <tbody>
          {% for t in tasks %}
          {% set r_low = (t.ref or '')|lower %}
          {% set n_low = (t.task_name or '')|lower %}
          {% set grp_code = 'MOTORE' if (r_low in ('engine', 'engine_tsoh') or 'motore' in n_low) else ('ELICA' if (r_low == 'propeller' or 'elica' in n_low) else 'CELLULA') %}
          <tr class="scad-main-row"
              data-idx="{{ loop.index0 }}"
              data-id="{{ t.id }}"
              data-group="{{ grp_code }}"
              data-name="{{ (t.task_name or '')|lower }}"
              data-rem-days="{{ t.rem_days_num if t.rem_days_num is not none else 999999 }}"
              data-rem-min="{{ t.rem_min_num if t.rem_min_num is not none else 999999999 }}">
            <td>
              <strong>{{ t.task_name }}</strong>
              {% if t.notes %}<div style="font-size:11px;color:#6b7280;">{{ t.notes }}</div>{% endif %}
              {% if t.applied_notes %}<div style="font-size:11px;color:#1d4ed8;">Applied: {{ t.applied_notes }}</div>{% endif %}
            </td>
            <td>{{ t.ref_label }}<div style="font-size:11px;color:#6b7280;">Att: {{ t.cur_hm }}</div></td>
            <td>
              {% if t.interval_days != '' %}{{ t.interval_days }} gg{% endif %}
              {% if t.interval_days != '' and t.interval_hm != '' %} / {% endif %}
              {% if t.interval_hm != '' %}{{ t.interval_hm }}{% endif %}
              {% if t.interval_days == '' and t.interval_hm == '' %}-{% endif %}
            </td>
            <td>
              {% if t.tolerance_days != '' and t.tolerance_days != 0 %}{{ t.tolerance_days }} gg{% endif %}
              {% if t.tolerance_days != '' and t.tolerance_days != 0 and t.tolerance_hm != '' and t.tolerance_hm != '0:00' %} / {% endif %}
              {% if t.tolerance_hm != '' and t.tolerance_hm != '0:00' %}{{ t.tolerance_hm }}{% endif %}
              {% if (t.tolerance_days == '' or t.tolerance_days == 0) and (t.tolerance_hm == '' or t.tolerance_hm == '0:00') %}-{% endif %}
            </td>
            <td>{{ fmt_dmy(t.last_date_disp) }}</td>
            <td>{{ t.last_hm }}</td>
            <td>{{ fmt_dmy(t.exp_date) }}</td>
            <td>{{ t.exp_hm }}</td>
            <td><strong>{{ t.rem_days }}</strong></td>
            <td><strong>{{ t.rem_hm }}</strong></td>
            <td><span class="badge {{ t.status }}">{{ "IN SCADENZA" if t.status == "IN_SCADENZA" else ("IN TOLLERANZA" if t.status == "IN_TOLLERANZA" else t.status) }}{{ t.tol_suffix if t.status != "OK" else "" }}</span></td>
            <td style="white-space:nowrap;">
              <button type="button" onclick="openEditTask({{ t.id }})" style="padding:4px 8px;font-size:12px;background:#0f766e;">Modifica</button>
              <form method="post" action="{{ url_for('delete_task', task_id=t.id) }}" onsubmit="return confirm('Eliminare la scadenza {{ t.task_name }}?');" style="display:inline;">
                <button type="submit" class="btn-del">X</button>
              </form>
            </td>
          </tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  <div id="editTaskModal" style="display:none;position:fixed;inset:0;background:rgba(0,0,0,.45);z-index:50;align-items:center;justify-content:center;">
    <div style="background:#fff;padding:20px;border-radius:8px;max-width:680px;width:92%;box-shadow:0 8px 24px rgba(0,0,0,.25);">
      <h3 style="margin-top:0;">Modifica Scadenza #<span id="edit_task_id_lbl"></span></h3>
      <form method="post" action="{{ url_for('edit_task') }}">
        <input type="hidden" name="task_id" id="edit_task_id">
        <div class="two-col">
          <div class="field"><label>Nome Ispezione / Voce</label><input type="text" name="task_name" id="edit_task_name" required></div>
          <div class="field">
            <label>Contatore Rif.</label>
            <select name="counter_ref" id="edit_counter_ref" style="width:100%;">
              <option value="airframe">Cellula (TTSN)</option>
              <option value="engine">Motore (TOSN)</option>
              <option value="engine_tsoh">Motore (TSOH)</option>
              <option value="propeller">Elica (TSOH)</option>
            </select>
          </div>
          <div class="field"><label>Intervallo Giorni</label><input type="number" name="interval_days" id="edit_interval_days" min="0"></div>
          <div class="field"><label>Intervallo Ore (h:mm)</label><input type="text" name="interval_hm" id="edit_interval_hm"></div>
          <div class="field"><label>Tolleranza Giorni</label><input type="number" name="tolerance_days" id="edit_tolerance_days" min="0"></div>
          <div class="field"><label>Tolleranza Ore (h:mm)</label><input type="text" name="tolerance_hm" id="edit_tolerance_hm"></div>
          <div class="field"><label>Applied Date (Ultima Esecuzione)</label><input type="date" name="last_date" id="edit_last_date"></div>
          <div class="field"><label>Applied Contatore (h:mm)</label><input type="text" name="last_hm" id="edit_last_hm"></div>
          <div class="field"><label>Note</label><input type="text" name="notes" id="edit_notes"></div>
          <div class="field"><label>Note Ultimo Applied</label><input type="text" name="applied_notes" id="edit_applied_notes"></div>
        </div>
        <div style="margin-top:14px;display:flex;gap:10px;">
          <button type="submit">Salva Modifiche</button>
          <button type="button" onclick="closeEditTask()" style="background:#6b7280;">Annulla</button>
        </div>
      </form>
    </div>
  </div>

  <script>
    const TASKS_DATA = {{ tasks|tojson }};
    function togglePanel(panelId) {
      const el = document.getElementById(panelId);
      if (!el) return;
      el.style.display = (el.style.display === 'none' || !el.style.display) ? 'block' : 'none';
    }
    function applyPresetCounter() {
      const preset = document.getElementById('batch_ref_preset');
      const inp = document.getElementById('batch_apply_hm');
      if (!preset || !inp) return;
      const opt = preset.options[preset.selectedIndex];
      if (opt && opt.getAttribute('data-hm')) {
        inp.value = opt.getAttribute('data-hm');
      }
    }
    function toggleAllBatch(state) {
      document.querySelectorAll('.batch-task-cb').forEach(cb => { cb.checked = state; });
      updateBatchCount();
    }
    function updateBatchCount() {
      const n = document.querySelectorAll('.batch-task-cb:checked').length;
      const el = document.getElementById('batch_sel_count');
      if (el) el.textContent = n + (n === 1 ? ' selezionata' : ' selezionate');
    }
    function openEditTask(id) {
      const t = TASKS_DATA.find(x => x.id === id);
      if (!t) return;
      document.getElementById('edit_task_id').value = t.id;
      document.getElementById('edit_task_id_lbl').textContent = t.id;
      document.getElementById('edit_task_name').value = t.task_name || '';
      document.getElementById('edit_counter_ref').value = t.ref || 'airframe';
      document.getElementById('edit_interval_days').value = t.interval_days !== '' ? t.interval_days : '';
      document.getElementById('edit_interval_hm').value = t.interval_hm || '';
      document.getElementById('edit_tolerance_days').value = t.tolerance_days !== '' ? t.tolerance_days : '';
      document.getElementById('edit_tolerance_hm').value = t.tolerance_hm || '';
      document.getElementById('edit_last_date').value = t.last_date || '';
      document.getElementById('edit_last_hm').value = t.last_hm_input || '';
      document.getElementById('edit_notes').value = t.notes || '';
      document.getElementById('edit_applied_notes').value = t.applied_notes || '';
      const modal = document.getElementById('editTaskModal');
      modal.style.display = 'flex';
    }
    function closeEditTask() {
      document.getElementById('editTaskModal').style.display = 'none';
    }
    function sortRowsGeneric(rows, ord, grpRank) {
      rows.sort((a, b) => {
        const nA = a.getAttribute('data-name') || '';
        const nB = b.getAttribute('data-name') || '';
        const idxA = parseInt(a.getAttribute('data-idx') || '0', 10);
        const idxB = parseInt(b.getAttribute('data-idx') || '0', 10);
        if (ord === 'group_name') {
          const gA = grpRank[a.getAttribute('data-group')] || 9;
          const gB = grpRank[b.getAttribute('data-group')] || 9;
          if (gA !== gB) return gA - gB;
          return nA.localeCompare(nB, 'it') || (idxA - idxB);
        }
        if (ord === 'name_asc') {
          return nA.localeCompare(nB, 'it') || (idxA - idxB);
        }
        if (ord === 'rem_days_asc') {
          const dA = parseFloat(a.getAttribute('data-rem-days') || '999999');
          const dB = parseFloat(b.getAttribute('data-rem-days') || '999999');
          return dA - dB || nA.localeCompare(nB, 'it');
        }
        if (ord === 'rem_days_desc') {
          const dA = parseFloat(a.getAttribute('data-rem-days-desc') || '-999999');
          const dB = parseFloat(b.getAttribute('data-rem-days-desc') || '-999999');
          return dB - dA || nA.localeCompare(nB, 'it');
        }
        if (ord === 'rem_min_asc') {
          const mA = parseFloat(a.getAttribute('data-rem-min') || '999999999');
          const mB = parseFloat(b.getAttribute('data-rem-min') || '999999999');
          return mA - mB || nA.localeCompare(nB, 'it');
        }
        if (ord === 'rem_min_desc') {
          const mA = parseFloat(a.getAttribute('data-rem-min-desc') || '-999999999');
          const mB = parseFloat(b.getAttribute('data-rem-min-desc') || '-999999999');
          return mB - mA || nA.localeCompare(nB, 'it');
        }
        return nA.localeCompare(nB, 'it') || (idxA - idxB);
      });
    }

    function filterAndSortScadenze() {
      const grpSel = document.getElementById('scad_group_filter');
      const ordSel = document.getElementById('scad_sort_order');
      const grp = grpSel ? grpSel.value : 'ALL';
      const ord = ordSel ? ordSel.value : 'id_asc';
      const grpRank = { MOTORE: 1, ELICA: 2, CELLULA: 3 };

      const tbody = document.querySelector('#scadenze_main_table tbody');
      if (tbody) {
        const rows = Array.from(tbody.querySelectorAll('tr.scad-main-row'));
        sortRowsGeneric(rows, ord, grpRank);
        let vis = 0;
        rows.forEach(r => {
          const rGrp = r.getAttribute('data-group') || 'CELLULA';
          const show = (grp === 'ALL') || (rGrp === grp);
          r.classList.remove('zebra-odd', 'zebra-even');
          if (show) {
            r.style.display = '';
            r.classList.add((vis % 2 === 1) ? 'zebra-even' : 'zebra-odd');
            vis++;
          } else {
            r.style.display = 'none';
          }
          tbody.appendChild(r);
        });
        const cntEl = document.getElementById('scad_visible_count');
        if (cntEl) cntEl.textContent = vis;
      }

      const repTbody = document.querySelector('#scad_report_table tbody');
      const repInfo = document.getElementById('scad_rep_filter_info');
      if (repTbody) {
        const rRows = Array.from(repTbody.querySelectorAll('tr.scad-rep-row'));
        sortRowsGeneric(rRows, ord, grpRank);
        let rVis = 0;
        rRows.forEach(r => {
          const rGrp = r.getAttribute('data-group') || 'CELLULA';
          const show = (grp === 'ALL') || (rGrp === grp);
          r.classList.remove('zebra-odd', 'zebra-even');
          if (show) {
            r.style.display = '';
            r.classList.add((rVis % 2 === 1) ? 'zebra-even' : 'zebra-odd');
            rVis++;
          } else {
            r.style.display = 'none';
          }
          repTbody.appendChild(r);
        });
        if (repInfo) {
          const grpTxt = (grpSel && grpSel.options[grpSel.selectedIndex]) ? grpSel.options[grpSel.selectedIndex].text : grp;
          const ordTxt = (ordSel && ordSel.options[ordSel.selectedIndex]) ? ordSel.options[ordSel.selectedIndex].text : ord;
          repInfo.textContent = `Filtro attivo: ${grpTxt} | Ordinamento: ${ordTxt} | Voci nel report: ${rVis}`;
        }
      }
    }
    window.addEventListener('DOMContentLoaded', function() {
      updateBatchCount();
      filterAndSortScadenze();
    });
  </script>

  {% elif tab == 'glasair_sb' %}
  <div class="section no-print" style="padding:12px 16px;">
    <div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center;justify-content:space-between;">
      <div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center;">
        <button type="button" onclick="toggleSbPanel('panel_add_sb')" style="background:#0f766e;">+ Aggiungi Glasair SB</button>
        <button type="button" onclick="toggleSbPanel('panel_import_sb')" style="background:#1d4ed8;">Sincronizza da Excel (GLASAIR SB)</button>
        <input type="text" id="sb_search_input" onkeyup="filterSbTable()" placeholder="Cerca number, ATA, title, a/c, none..." size="32">
        <select id="sb_status_filter" onchange="filterSbTable()">
          <option value="ALL">Tutte le voci</option>
          <option value="APPLICABLE">Solo Applicabili (none vuoto)</option>
          <option value="EXCLUDED">Esclusi (con motivo in none)</option>
          <option value="BUILDING">Building Phase (1)</option>
          <option value="APPLIED">Con Applied registrato</option>
          <option value="DUE">Scaduti / In Scadenza</option>
        </select>
        <select id="sb_sort_select" onchange="applySbSortFromSelect()">
          <option value="default:asc">Ordina: Predefinito</option>
          <option value="number:asc">Numero (crescente)</option>
          <option value="number:desc">Numero (decrescente)</option>
          <option value="date:asc">Data emissione (più vecchi)</option>
          <option value="date:desc">Data emissione (più recenti)</option>
          <option value="ata:asc">Capitolo ATA (crescente)</option>
          <option value="ata:desc">Capitolo ATA (decrescente)</option>
          <option value="title:asc">Titolo (A → Z)</option>
          <option value="title:desc">Titolo (Z → A)</option>
        </select>
      </div>
      <button type="button" onclick="window.print()" style="background:#374151;">Stampa / Salva PDF</button>
    </div>

    <div id="panel_import_sb" style="display:{{ 'block' if glasair_sbs|length == 0 else 'none' }};margin-top:14px;padding-top:14px;border-top:1px solid #e5e7eb;">
      <h3 style="margin-top:0;">Importa / Sincronizza il foglio "GLASAIR SB" da Excel</h3>
      <div style="display:flex;flex-wrap:wrap;gap:14px;align-items:end;">
        <form method="post" action="{{ url_for('sync_glasair_sb_nas') }}">
          <button type="submit" style="background:#0f766e;">Importa direttamente dal file Excel su NAS</button>
        </form>
        <form method="post" action="{{ url_for('import_glasair_sb_excel') }}" enctype="multipart/form-data" class="form-row">
          <div class="form-col"><label>Seleziona file Excel (.xlsx)</label><input type="file" name="sb_xlsx" accept=".xlsx" required></div>
          <div class="form-col"><button type="submit">Carica e Importa</button></div>
        </form>
      </div>
    </div>

    <div id="panel_add_sb" style="display:none;margin-top:14px;padding-top:14px;border-top:1px solid #e5e7eb;">
      <h3 style="margin-top:0;">Aggiungi Nuovo Service Bulletin (GLASAIR SB)</h3>
      <form method="post" action="{{ url_for('add_glasair_sb') }}" class="form-row">
        <div class="form-col"><label>number</label><input type="text" name="number" placeholder="Es. 152" required size="8"></div>
        <div class="form-col"><label>issue date</label><input type="date" name="issue_date"></div>
        <div class="form-col"><label>ATA</label><input type="text" name="ata" placeholder="32" size="5"></div>
        <div class="form-col"><label>title</label><input type="text" name="title" placeholder="Titolo Service Bulletin" required size="28"></div>
        <div class="form-col"><label>a/c</label><input type="text" name="ac_model" placeholder="1,2,3" size="7"></div>
        <div class="form-col"><label>none (solo se N/A)</label><input type="text" name="none_reason" placeholder="es. model, s/n" size="12"></div>
        <div class="form-col"><label>building phase</label><select name="building_phase"><option value="">-</option><option value="1">1</option></select></div>
        <div class="form-col"><label>when required</label><select name="when_required"><option value="">-</option><option value="1">1</option></select></div>
        <div class="form-col"><label>once</label><select name="once_flag"><option value="">-</option><option value="1">1</option></select></div>
        <div class="form-col"><label>days (int.)</label><input type="number" name="interval_days" min="0" style="width:72px"></div>
        <div class="form-col"><label>houres (int.)</label><input type="text" name="interval_hm" placeholder="0:00" size="7"></div>
        <div class="form-col"><label>applied date</label><input type="date" name="applied_date"></div>
        <div class="form-col"><label>applied houres</label><input type="text" name="applied_hm" placeholder="0:00" size="7"></div>
        <div class="form-col"><label>note</label><input type="text" name="notes" size="14"></div>
        <div class="form-col"><button type="submit">Salva SB</button></div>
      </form>
    </div>
  </div>

  <div id="printable_sb_section" class="section">
    <div class="print-header">
      <h2>{{ counters.cfg.registration }} — {{ counters.cfg.aircraft_type }} | GLASAIR SB</h2>
      <div class="pmeta">
        Motore: {{ counters.cfg.engine_model }} (S/N {{ counters.cfg.engine_serial }}) | Cellula TTSN: {{ fmt_hm(counters.airframe_min) }} | Stampato il {{ today }} ({{ script_name }})
      </div>
    </div>
    <h2>GLASAIR SB (<span id="sb_visible_count">{{ glasair_sbs|length }}</span> di {{ glasair_sbs|length }} voci)</h2>
    <div class="scroll" style="max-height:580px;">
      <table id="glasair_sb_table" class="sticky-two-row">
        <thead>
          <tr>
            <th rowspan="2" onclick="toggleSbSort('number')" style="cursor:pointer;user-select:none;" title="Ordina per Numero">NUMBER <span id="sort_ind_number">↕</span></th>
            <th rowspan="2" onclick="toggleSbSort('date')" style="cursor:pointer;user-select:none;" title="Ordina per Data">ISSUE DATE <span id="sort_ind_date">↕</span></th>
            <th rowspan="2" onclick="toggleSbSort('ata')" style="cursor:pointer;user-select:none;" title="Ordina per Capitolo ATA">ATA <span id="sort_ind_ata">↕</span></th>
            <th rowspan="2" onclick="toggleSbSort('title')" style="cursor:pointer;user-select:none;" title="Ordina per Titolo">TITLE <span id="sort_ind_title">↕</span></th>
            <th colspan="7" style="text-align:center;border-left:1px solid #cbd5e1;">APPLICABILITY</th>
            <th colspan="2" style="text-align:center;border-left:1px solid #cbd5e1;">APPLIED</th>
            <th colspan="2" style="text-align:center;border-left:1px solid #cbd5e1;">EXPIRES</th>
            <th colspan="2" style="text-align:center;border-left:1px solid #cbd5e1;">REMAINING</th>
            <th rowspan="2" style="border-left:1px solid #cbd5e1;">NOTE</th>
            <th rowspan="2">PDF</th>
            <th rowspan="2" class="no-print">AZIONI</th>
          </tr>
          <tr>
            <th style="top:32px;border-left:1px solid #cbd5e1;">A/C</th>
            <th style="top:32px;">NONE</th>
            <th style="top:32px;">BUILDING PHASE</th>
            <th style="top:32px;">WHEN REQUIRED</th>
            <th style="top:32px;">ONCE</th>
            <th style="top:32px;">DAYS</th>
            <th style="top:32px;">HOURES</th>
            <th style="top:32px;border-left:1px solid #cbd5e1;">DAYS</th>
            <th style="top:32px;">HOURES</th>
            <th style="top:32px;border-left:1px solid #cbd5e1;">DAY</th>
            <th style="top:32px;">HOURES</th>
            <th style="top:32px;border-left:1px solid #cbd5e1;">DAYS</th>
            <th style="top:32px;">HOURES</th>
          </tr>
        </thead>
        <tbody>
          {% for sb in glasair_sbs %}
          <tr class="sb-row"
              data-idx="{{ loop.index0 }}"
              data-number="{{ (sb.number or '')|lower }}"
              data-date="{{ sb.issue_date or '' }}"
              data-ata="{{ (sb.ata or '')|lower }}"
              data-title="{{ (sb.title or '')|lower }}"
              data-search="{{ (sb.number or '')|lower }} {{ (sb.ata_disp or '')|lower }} {{ (sb.title or '')|lower }} {{ (sb.ac_disp or '')|lower }} {{ (sb.none_disp or '')|lower }} {{ (sb.notes or '')|lower }}"
              data-excluded="{{ '1' if sb.is_excluded else '0' }}"
              data-bp="{{ '1' if sb.bp_flag == '1' else '0' }}"
              data-applied="{{ '1' if sb.is_applied else '0' }}"
              data-due="{{ '1' if sb.rem_badge in ('SCADUTA', 'IN_SCADENZA') else '0' }}">
            <td><strong>{{ sb.number or '-' }}</strong></td>
            <td style="white-space:nowrap;">{{ fmt_dmy(sb.issue_date) }}</td>
            <td>{{ sb.ata_disp }}</td>
            <td>{{ sb.title or '-' }}</td>
            <td style="border-left:1px solid #d1d5db;">{{ sb.ac_disp }}</td>
            <td>{% if sb.is_excluded %}<span class="dir-excl-val">{{ sb.none_disp }}</span>{% endif %}</td>
            <td style="text-align:center;">{% if sb.bp_flag == '1' %}<span class="dir-flag-val">1</span>{% else %}-{% endif %}</td>
            <td style="text-align:center;">{% if sb.wr_flag == '1' %}<span class="dir-flag-val">1</span>{% else %}-{% endif %}</td>
            <td style="text-align:center;">{% if sb.once_flag == '1' %}<span class="dir-flag-val">1</span>{% else %}-{% endif %}</td>
            <td>{{ sb.int_days_disp }}</td>
            <td>{{ sb.int_hm_disp }}</td>
            <td style="border-left:1px solid #d1d5db;white-space:nowrap;">{{ fmt_dmy(sb.applied_date_disp) }}</td>
            <td style="white-space:nowrap;">{{ sb.applied_hm_disp }}</td>
            <td style="border-left:1px solid #d1d5db;white-space:nowrap;">{{ fmt_dmy(sb.expires_date_disp) }}</td>
            <td style="white-space:nowrap;">{{ sb.expires_hm_disp }}</td>
            <td style="border-left:1px solid #d1d5db;white-space:nowrap;">{% if sb.rem_badge and sb.rem_days != '-' %}<span class="dir-rem-val">{{ sb.rem_days }}</span>{% else %}{{ sb.rem_days }}{% endif %}</td>
            <td style="white-space:nowrap;">{% if sb.rem_badge and sb.rem_hm != '-' %}<span class="dir-rem-val">{{ sb.rem_hm }}</span>{% else %}{{ sb.rem_hm }}{% endif %}</td>
            <td style="border-left:1px solid #d1d5db;">{{ sb.notes or '-' }}</td>
            <td>
              {% if sb.link_type == 'nas_file' and sb.link_target %}
                <a href="{{ url_for('serve_doc', rel_path=sb.link_target) }}" target="_blank">PDF</a>
              {% elif sb.link_type == 'url' and sb.link_target %}
                <a href="{{ sb.link_target }}" target="_blank" rel="noopener noreferrer">Link</a>
              {% else %}-{% endif %}
            </td>
            <td class="no-print" style="white-space:nowrap;">
              <button type="button" onclick="openEditSb({{ sb.id }})" style="padding:4px 8px;font-size:12px;background:#0f766e;">Modifica</button>
              <form method="post" action="{{ url_for('delete_glasair_sb', sb_id=sb.id) }}" onsubmit="return confirm('Eliminare Glasair SB {{ sb.number or sb.id }}?');" style="display:inline;">
                <button type="submit" class="btn-del">X</button>
              </form>
            </td>
          </tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  <div id="editSbModal" class="no-print" style="display:none;position:fixed;inset:0;background:rgba(0,0,0,.45);z-index:50;align-items:center;justify-content:center;">
    <div style="background:#fff;padding:20px;border-radius:8px;max-width:740px;width:94%;box-shadow:0 8px 24px rgba(0,0,0,.25);max-height:90vh;overflow-y:auto;">
      <h3 style="margin-top:0;">Modifica GLASAIR SB #<span id="edit_sb_id_lbl"></span></h3>
      <form method="post" action="{{ url_for('edit_glasair_sb') }}">
        <input type="hidden" name="sb_id" id="edit_sb_id">
        <div class="two-col">
          <div class="field"><label>number</label><input type="text" name="number" id="edit_sb_number" required></div>
          <div class="field"><label>issue date</label><input type="date" name="issue_date" id="edit_sb_issue_date"></div>
          <div class="field"><label>ATA</label><input type="text" name="ata" id="edit_sb_ata"></div>
          <div class="field"><label>a/c</label><input type="text" name="ac_model" id="edit_sb_ac_model"></div>
          <div class="field" style="grid-column:1 / -1;"><label>title</label><input type="text" name="title" id="edit_sb_title" required></div>
          <div class="field"><label>none (motivo esclusione, lasciare vuoto se applicabile)</label><input type="text" name="none_reason" id="edit_sb_none_reason"></div>
          <div class="field"><label>building phase</label><select name="building_phase" id="edit_sb_building_phase" style="width:100%;"><option value="">-</option><option value="1">1</option></select></div>
          <div class="field"><label>when required</label><select name="when_required" id="edit_sb_when_required" style="width:100%;"><option value="">-</option><option value="1">1</option></select></div>
          <div class="field"><label>once</label><select name="once_flag" id="edit_sb_once_flag" style="width:100%;"><option value="">-</option><option value="1">1</option></select></div>
          <div class="field"><label>applicability -> days (intervallo gg)</label><input type="number" name="interval_days" id="edit_sb_interval_days" min="0"></div>
          <div class="field"><label>applicability -> houres (intervallo h:mm)</label><input type="text" name="interval_hm" id="edit_sb_interval_hm" placeholder="0:00"></div>
          <div class="field"><label>applied -> days (data esecuzione)</label><input type="date" name="applied_date" id="edit_sb_applied_date"></div>
          <div class="field"><label>applied -> houres (ore esecuzione h:mm)</label><input type="text" name="applied_hm" id="edit_sb_applied_hm" placeholder="0:00"></div>
          <div class="field"><label>Tipo Link PDF</label><select name="link_type" id="edit_sb_link_type" style="width:100%;"><option value="nas_file">File su NAS</option><option value="url">URL Esterno</option></select></div>
          <div class="field"><label>Percorso File NAS / URL</label><input type="text" name="link_target" id="edit_sb_link_target"></div>
          <div class="field" style="grid-column:1 / -1;"><label>note</label><input type="text" name="notes" id="edit_sb_notes"></div>
        </div>
        <div style="margin-top:14px;display:flex;gap:10px;">
          <button type="submit">Salva Modifiche SB</button>
          <button type="button" onclick="closeEditSb()" style="background:#6b7280;">Annulla</button>
        </div>
      </form>
    </div>
  </div>

  <script>
    const SBS_DATA = {{ glasair_sbs|tojson }};
    function toggleSbPanel(id) {
      const el = document.getElementById(id);
      if (!el) return;
      el.style.display = (el.style.display === 'none' || !el.style.display) ? 'block' : 'none';
    }
    function filterSbTable() {
      const q = (document.getElementById('sb_search_input').value || '').toLowerCase().trim();
      const st = document.getElementById('sb_status_filter').value;
      const rows = document.querySelectorAll('#glasair_sb_table tbody tr.sb-row');
      let vis = 0;
      rows.forEach(tr => {
        const hay = tr.getAttribute('data-search') || '';
        const isExcl = tr.getAttribute('data-excluded') === '1';
        const isBp = tr.getAttribute('data-bp') === '1';
        const isApplied = tr.getAttribute('data-applied') === '1';
        const isDue = tr.getAttribute('data-due') === '1';
        let ok = !q || hay.includes(q);
        if (ok && st === 'APPLICABLE') ok = !isExcl;
        else if (ok && st === 'EXCLUDED') ok = isExcl;
        else if (ok && st === 'BUILDING') ok = isBp;
        else if (ok && st === 'APPLIED') ok = isApplied;
        else if (ok && st === 'DUE') ok = isDue;
        tr.style.display = ok ? '' : 'none';
        if (ok) vis++;
      });
      const cntEl = document.getElementById('sb_visible_count');
      if (cntEl) cntEl.textContent = vis;
    }
    function openEditSb(id) {
      const s = SBS_DATA.find(x => x.id === id);
      if (!s) return;
      document.getElementById('edit_sb_id').value = s.id;
      document.getElementById('edit_sb_id_lbl').textContent = s.id;
      document.getElementById('edit_sb_number').value = s.number || '';
      document.getElementById('edit_sb_issue_date').value = s.issue_date || '';
      document.getElementById('edit_sb_ata').value = s.ata || '';
      document.getElementById('edit_sb_ac_model').value = s.ac_model || '';
      document.getElementById('edit_sb_title').value = s.title || '';
      document.getElementById('edit_sb_none_reason').value = s.none_reason || '';
      document.getElementById('edit_sb_building_phase').value = s.bp_flag || '';
      document.getElementById('edit_sb_when_required').value = s.wr_flag || '';
      document.getElementById('edit_sb_once_flag').value = s.once_flag || '';
      document.getElementById('edit_sb_interval_days').value = s.int_days_val !== '' ? s.int_days_val : '';
      document.getElementById('edit_sb_interval_hm').value = s.int_hm_val || '';
      document.getElementById('edit_sb_applied_date').value = s.applied_date || '';
      document.getElementById('edit_sb_applied_hm').value = s.applied_hm_input || '';
      document.getElementById('edit_sb_link_type').value = s.link_type || 'nas_file';
      document.getElementById('edit_sb_link_target').value = s.link_target || '';
      document.getElementById('edit_sb_notes').value = s.notes || '';
      document.getElementById('editSbModal').style.display = 'flex';
    }
    function closeEditSb() { document.getElementById('editSbModal').style.display = 'none'; }
    let currentSbSortField = 'default', currentSbSortDir = 'asc';
    const collatorNat = new Intl.Collator('it', { numeric: true, sensitivity: 'base' });
    function toggleSbSort(field) {
      if (currentSbSortField === field) currentSbSortDir = (currentSbSortDir === 'asc') ? 'desc' : 'asc';
      else { currentSbSortField = field; currentSbSortDir = 'asc'; }
      const sel = document.getElementById('sb_sort_select');
      if (sel) {
        const val = currentSbSortField + ':' + currentSbSortDir;
        if ([...sel.options].some(o => o.value === val)) sel.value = val;
      }
      sortSbTable(currentSbSortField, currentSbSortDir);
    }
    function applySbSortFromSelect() {
      const sel = document.getElementById('sb_sort_select');
      if (!sel) return;
      const parts = sel.value.split(':');
      currentSbSortField = parts[0] || 'default';
      currentSbSortDir = parts[1] || 'asc';
      sortSbTable(currentSbSortField, currentSbSortDir);
    }
    function sortSbTable(field, dir) {
      const tbody = document.querySelector('#glasair_sb_table tbody');
      if (!tbody) return;
      const rows = Array.from(tbody.querySelectorAll('tr.sb-row'));
      const mult = (dir === 'desc') ? -1 : 1;
      rows.sort((a, b) => {
        if (field === 'default') return (parseInt(a.getAttribute('data-idx') || '0', 10) - parseInt(b.getAttribute('data-idx') || '0', 10));
        const va = (a.getAttribute('data-' + field) || '').trim();
        const vb = (b.getAttribute('data-' + field) || '').trim();
        if (!va && !vb) return 0;
        if (!va) return 1;
        if (!vb) return -1;
        return mult * collatorNat.compare(va, vb);
      });
      rows.forEach(r => tbody.appendChild(r));
      ['number', 'date', 'ata', 'title'].forEach(f => {
        const ind = document.getElementById('sort_ind_' + f);
        if (!ind) return;
        ind.textContent = (f === field) ? ((dir === 'asc') ? '▲' : '▼') : '↕';
      });
      if (typeof syncStickyTwoRowHeaders === 'function') syncStickyTwoRowHeaders();
    }
  </script>

  {% elif tab in ('engine_sb', 'engine_ad', 'propeller_sb', 'propeller_ad') %}
  {% set is_ad = tab in ('engine_ad', 'propeller_ad') %}
  {% set is_prop = tab in ('propeller_sb', 'propeller_ad') %}
  {% set dir_rows = propeller_ads if tab == 'propeller_ad' else (engine_ads if tab == 'engine_ad' else (propeller_sbs if tab == 'propeller_sb' else engine_sbs)) %}
  {% set sec_label = 'PROPELLER AD' if tab == 'propeller_ad' else ('ENGINE AD' if tab == 'engine_ad' else ('PROPELLER SB' if tab == 'propeller_sb' else 'ENGINE SB')) %}
  {% set add_ep = 'add_propeller_ad' if tab == 'propeller_ad' else ('add_engine_ad' if tab == 'engine_ad' else ('add_propeller_sb' if tab == 'propeller_sb' else 'add_engine_sb')) %}
  {% set edit_ep = 'edit_propeller_ad' if tab == 'propeller_ad' else ('edit_engine_ad' if tab == 'engine_ad' else ('edit_propeller_sb' if tab == 'propeller_sb' else 'edit_engine_sb')) %}
  {% set del_ep = 'delete_propeller_ad' if tab == 'propeller_ad' else ('delete_engine_ad' if tab == 'engine_ad' else ('delete_propeller_sb' if tab == 'propeller_sb' else 'delete_engine_sb')) %}
  {% set sync_nas_ep = 'sync_propeller_ad_nas' if tab == 'propeller_ad' else ('sync_engine_ad_nas' if tab == 'engine_ad' else ('sync_propeller_sb_nas' if tab == 'propeller_sb' else 'sync_engine_sb_nas')) %}
  {% set imp_xl_ep = 'import_propeller_ad_excel' if tab == 'propeller_ad' else ('import_engine_ad_excel' if tab == 'engine_ad' else ('import_propeller_sb_excel' if tab == 'propeller_sb' else 'import_engine_sb_excel')) %}
  {% set file_field_name = 'prop_ad_xlsx' if tab == 'propeller_ad' else ('eng_ad_xlsx' if tab == 'engine_ad' else ('prop_sb_xlsx' if tab == 'propeller_sb' else 'eng_sb_xlsx')) %}
  {% set print_box_id = 'printable_prop_ad_section' if tab == 'propeller_ad' else ('printable_eng_ad_section' if tab == 'engine_ad' else ('printable_prop_sb_section' if tab == 'propeller_sb' else 'printable_eng_sb_section')) %}

  <div class="section no-print" style="padding:12px 16px;">
    <div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center;justify-content:space-between;">
      <div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center;">
        <button type="button" onclick="toggleDirPanel('panel_add_dir')" style="background:#0f766e;">+ Aggiungi {{ sec_label }}</button>
        <button type="button" onclick="toggleDirPanel('panel_import_dir')" style="background:#1d4ed8;">Sincronizza da Excel ({{ sec_label }})</button>
        <input type="text" id="dir_search_input" onkeyup="filterDirTable()" placeholder="Cerca number, title, none, note..." size="32">
        <select id="dir_status_filter" onchange="filterDirTable()">
          <option value="ALL">Tutte le voci</option>
          <option value="APPLICABLE">Solo Applicabili (none vuoto)</option>
          <option value="EXCLUDED">Esclusi (con motivo in none)</option>
          <option value="IF_REQ">If required valorizzato</option>
          <option value="APPLIED">Con Applied registrato</option>
          <option value="DUE">Scaduti / In Scadenza</option>
        </select>
        <select id="dir_sort_select" onchange="applyDirSortFromSelect()">
          <option value="default:asc">Ordina: Predefinito</option>
          <option value="number:asc">Numero (crescente)</option>
          <option value="number:desc">Numero (decrescente)</option>
          <option value="date:asc">Data emissione (più vecchi)</option>
          <option value="date:desc">Data emissione (più recenti)</option>
          <option value="title:asc">Titolo (A → Z)</option>
          <option value="title:desc">Titolo (Z → A)</option>
        </select>
      </div>
      <button type="button" onclick="window.print()" style="background:#374151;">Stampa / Salva PDF</button>
    </div>

    <div id="panel_import_dir" style="display:{{ 'block' if dir_rows|length == 0 else 'none' }};margin-top:14px;padding-top:14px;border-top:1px solid #e5e7eb;">
      <h3 style="margin-top:0;">Importa / Sincronizza il foglio "{{ sec_label }}" da Excel</h3>
      <div style="display:flex;flex-wrap:wrap;gap:14px;align-items:end;">
        <form method="post" action="{{ url_for(sync_nas_ep) }}">
          <button type="submit" style="background:#0f766e;">Importa direttamente dal file Excel su NAS</button>
        </form>
        <form method="post" action="{{ url_for(imp_xl_ep) }}" enctype="multipart/form-data" class="form-row">
          <div class="form-col"><label>Seleziona file Excel (.xlsx)</label><input type="file" name="{{ file_field_name }}" accept=".xlsx" required></div>
          <div class="form-col"><button type="submit">Carica e Importa</button></div>
        </form>
      </div>
    </div>

    <div id="panel_add_dir" style="display:none;margin-top:14px;padding-top:14px;border-top:1px solid #e5e7eb;">
      <h3 style="margin-top:0;">Aggiungi Nuova Voce ({{ sec_label }})</h3>
      <form method="post" action="{{ url_for(add_ep) }}" class="form-row">
        <div class="form-col"><label>number</label><input type="text" name="number" placeholder="Codice/Numero" required size="12"></div>
        <div class="form-col"><label>issue date</label><input type="date" name="issue_date"></div>
        <div class="form-col"><label>title</label><input type="text" name="title" placeholder="Titolo" required size="30"></div>
        {% if is_ad %}
        <div class="form-col"><label>EASA ref</label><input type="text" name="easa_ref" size="11"></div>
        <div class="form-col"><label>SB ref</label><input type="text" name="sb_ref" size="11"></div>
        {% endif %}
        <div class="form-col"><label>none (solo se N/A)</label><input type="text" name="none_reason" placeholder="es. model, s/n" size="12"></div>
        <div class="form-col"><label>if required</label><input type="text" name="when_required" placeholder="1 / O/H" size="8"></div>
        <div class="form-col"><label>once</label><select name="once_flag"><option value="">-</option><option value="1">1</option></select></div>
        <div class="form-col"><label>days (int.)</label><input type="number" name="interval_days" min="0" style="width:72px"></div>
        <div class="form-col"><label>houres (int.)</label><input type="text" name="interval_hm" placeholder="0:00" size="8"></div>
        <div class="form-col"><label>applied date</label><input type="date" name="applied_date"></div>
        <div class="form-col"><label>applied houres</label><input type="text" name="applied_hm" placeholder="0:00" size="8"></div>
        <div class="form-col"><label>NOTE</label><input type="text" name="notes" size="16"></div>
        <div class="form-col"><button type="submit">Salva</button></div>
      </form>
    </div>
  </div>

  <div id="{{ print_box_id }}" class="section">
    <div class="print-header">
      <h2>{{ counters.cfg.registration }} — {{ counters.cfg.aircraft_type }} | {{ sec_label }}</h2>
      <div class="pmeta">
        {% if is_prop %}
        Elica: {{ counters.cfg.prop_model }} (S/N {{ counters.cfg.prop_serial }}) | Elica TSOH: {{ fmt_hm(counters.prop_tsoh_min) }}
        {% else %}
        Motore: {{ counters.cfg.engine_model }} (S/N {{ counters.cfg.engine_serial }}) | Motore TOSN: {{ fmt_hm(counters.engine_tosn_min) }} | Motore TSOH: {{ fmt_hm(counters.engine_tsoh_min) }}
        {% endif %}
        | Stampato il {{ today }} ({{ script_name }})
      </div>
    </div>
    <h2>{{ sec_label }} (<span id="dir_visible_count">{{ dir_rows|length }}</span> di {{ dir_rows|length }} voci)</h2>
    <div class="scroll" style="max-height:580px;">
      <table id="directives_unified_table" class="sticky-two-row">
        <thead>
          <tr>
            <th rowspan="2" onclick="toggleDirSort('number')" style="cursor:pointer;user-select:none;" title="Ordina per Numero">NUMBER <span id="dir_sort_ind_number">↕</span></th>
            <th rowspan="2" onclick="toggleDirSort('date')" style="cursor:pointer;user-select:none;" title="Ordina per Data">ISSUE DATE <span id="dir_sort_ind_date">↕</span></th>
            <th rowspan="2" onclick="toggleDirSort('title')" style="cursor:pointer;user-select:none;" title="Ordina per Titolo">TITLE <span id="dir_sort_ind_title">↕</span></th>
            <th colspan="5" style="text-align:center;border-left:1px solid #cbd5e1;">APPLICABILITY</th>
            <th colspan="2" style="text-align:center;border-left:1px solid #cbd5e1;">APPLIED</th>
            <th colspan="2" style="text-align:center;border-left:1px solid #cbd5e1;">EXPIRES</th>
            <th colspan="2" style="text-align:center;border-left:1px solid #cbd5e1;">REMAINING</th>
            <th rowspan="2" style="border-left:1px solid #cbd5e1;">NOTE</th>
            <th rowspan="2">DOC</th>
            <th rowspan="2" class="no-print">AZIONI</th>
          </tr>
          <tr>
            <th style="top:32px;border-left:1px solid #cbd5e1;">NONE</th>
            <th style="top:32px;">IF REQ.ED</th>
            <th style="top:32px;">ONCE</th>
            <th style="top:32px;">DAYS</th>
            <th style="top:32px;">HOURES</th>
            <th style="top:32px;border-left:1px solid #cbd5e1;">DAYS</th>
            <th style="top:32px;">HOURES</th>
            <th style="top:32px;border-left:1px solid #cbd5e1;">DAY</th>
            <th style="top:32px;">HOURES</th>
            <th style="top:32px;border-left:1px solid #cbd5e1;">DAYS</th>
            <th style="top:32px;">HOURES</th>
          </tr>
        </thead>
        <tbody>
          {% for item in dir_rows %}
          {% set row_num = (item.num_disp if is_ad else item.number) or '-' %}
          <tr class="dir-row"
              data-idx="{{ loop.index0 }}"
              data-number="{{ (row_num if row_num != '-' else '')|lower }}"
              data-date="{{ item.issue_date or '' }}"
              data-title="{{ (item.title or '')|lower }}"
              data-search="{{ (row_num or '')|lower }} {{ (item.easa_disp or '')|lower }} {{ (item.sb_disp or '')|lower }} {{ (item.title or '')|lower }} {{ (item.none_disp or '')|lower }} {{ (item.wr_flag or '')|lower }} {{ (item.notes or '')|lower }}"
              data-excluded="{{ '1' if item.is_excluded else '0' }}"
              data-ifreq="{{ '1' if item.wr_flag else '0' }}"
              data-applied="{{ '1' if item.is_applied else '0' }}"
              data-due="{{ '1' if item.rem_badge in ('SCADUTA', 'IN_SCADENZA') else '0' }}">
            <td style="white-space:nowrap;">
              {% if item.link_type == 'url' and item.link_target and row_num != '-' %}
                <a href="{{ item.link_target }}" target="_blank" rel="noopener noreferrer"><strong>{{ row_num }}</strong></a>
              {% elif item.link_type == 'nas_file' and item.link_target and row_num != '-' %}
                <a href="{{ url_for('serve_doc', rel_path=item.link_target) }}" target="_blank"><strong>{{ row_num }}</strong></a>
              {% else %}
                <strong>{{ row_num }}</strong>
              {% endif %}
            </td>
            <td style="white-space:nowrap;">{{ fmt_dmy(item.issue_date) }}</td>
            <td>
              {{ item.title or '-' }}
              {% if is_ad and (item.easa_disp != '-' or item.sb_disp != '-') %}
              <div style="font-size:11px;color:#4b5563;">
                {% if item.easa_disp != '-' %}EASA: {{ item.easa_disp }}{% endif %}
                {% if item.easa_disp != '-' and item.sb_disp != '-' %} | {% endif %}
                {% if item.sb_disp != '-' %}SB: {{ item.sb_disp }}{% endif %}
              </div>
              {% endif %}
            </td>
            <td style="border-left:1px solid #d1d5db;">{% if item.is_excluded %}<span class="dir-excl-val">{{ item.none_disp }}</span>{% endif %}</td>
            <td style="text-align:center;">{% if item.wr_flag %}<span class="dir-flag-val">{{ item.wr_flag }}</span>{% else %}-{% endif %}</td>
            <td style="text-align:center;">{% if item.once_flag == '1' %}<span class="dir-flag-val">1</span>{% else %}-{% endif %}</td>
            <td>{{ item.int_days_disp }}</td>
            <td style="white-space:nowrap;">{{ item.int_hm_disp }}</td>
            <td style="border-left:1px solid #d1d5db;white-space:nowrap;">{{ fmt_dmy(item.applied_date_disp) }}</td>
            <td style="white-space:nowrap;">{{ item.applied_hm_disp }}</td>
            <td style="border-left:1px solid #d1d5db;white-space:nowrap;">{{ fmt_dmy(item.expires_date_disp) }}</td>
            <td style="white-space:nowrap;">{{ item.expires_hm_disp }}</td>
            <td style="border-left:1px solid #d1d5db;white-space:nowrap;">{% if item.rem_badge and item.rem_days != '-' %}<span class="dir-rem-val">{{ item.rem_days }}</span>{% else %}{{ item.rem_days }}{% endif %}</td>
            <td style="white-space:nowrap;">{% if item.rem_badge and item.rem_hm != '-' %}<span class="dir-rem-val">{{ item.rem_hm }}</span>{% else %}{{ item.rem_hm }}{% endif %}</td>
            <td style="border-left:1px solid #d1d5db;">{{ item.notes or '-' }}</td>
            <td style="white-space:nowrap;">
              {% set has_doc = false %}
              {% if item.link_type == 'url' and item.link_target %}
                <a href="{{ item.link_target }}" target="_blank" rel="noopener noreferrer">{{ 'FAA' if is_ad else 'Link' }}</a>
                {% set has_doc = true %}
              {% elif item.link_type == 'nas_file' and item.link_target %}
                <a href="{{ url_for('serve_doc', rel_path=item.link_target) }}" target="_blank">PDF</a>
                {% set has_doc = true %}
              {% endif %}
              {% if is_ad and item.easa_link %}
                {% if has_doc %} | {% endif %}<a href="{{ url_for('serve_doc', rel_path=item.easa_link) }}" target="_blank">EASA</a>
                {% set has_doc = true %}
              {% endif %}
              {% if is_ad and item.sb_link %}
                {% if has_doc %} | {% endif %}<a href="{{ url_for('serve_doc', rel_path=item.sb_link) }}" target="_blank">SB</a>
                {% set has_doc = true %}
              {% endif %}
              {% if not has_doc %}-{% endif %}
            </td>
            <td class="no-print" style="white-space:nowrap;">
              <button type="button" onclick="openEditDir({{ item.id }})" style="padding:4px 8px;font-size:12px;background:#0f766e;">Modifica</button>
              <form method="post" action="{{ url_for(del_ep, ad_id=item.id) if is_ad else url_for(del_ep, sb_id=item.id) }}" onsubmit="return confirm('Eliminare {{ sec_label }} {{ row_num if row_num != '-' else item.id }}?');" style="display:inline;">
                <button type="submit" class="btn-del">X</button>
              </form>
            </td>
          </tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  <div id="editDirModal" class="no-print" style="display:none;position:fixed;inset:0;background:rgba(0,0,0,.45);z-index:50;align-items:center;justify-content:center;">
    <div style="background:#fff;padding:20px;border-radius:8px;max-width:740px;width:94%;box-shadow:0 8px 24px rgba(0,0,0,.25);max-height:90vh;overflow-y:auto;">
      <h3 style="margin-top:0;">Modifica {{ sec_label }} #<span id="edit_dir_id_lbl"></span></h3>
      <form method="post" action="{{ url_for(edit_ep) }}">
        <input type="hidden" name="{{ 'ad_id' if is_ad else 'sb_id' }}" id="edit_dir_id">
        <div class="two-col">
          <div class="field"><label>number</label><input type="text" name="number" id="edit_dir_number" {{ 'required' if not is_ad else '' }}></div>
          <div class="field"><label>issue date</label><input type="date" name="issue_date" id="edit_dir_issue_date"></div>
          {% if is_ad %}
          <div class="field"><label>EASA reference</label><input type="text" name="easa_ref" id="edit_dir_easa_ref"></div>
          <div class="field"><label>SB reference</label><input type="text" name="sb_ref" id="edit_dir_sb_ref"></div>
          {% endif %}
          <div class="field" style="grid-column:1 / -1;"><label>title</label><input type="text" name="title" id="edit_dir_title" required></div>
          <div class="field"><label>none (motivo esclusione, lasciare vuoto se applicabile)</label><input type="text" name="none_reason" id="edit_dir_none_reason"></div>
          <div class="field"><label>if req.ed (es. 1, O/H, oppure vuoto)</label><input type="text" name="when_required" id="edit_dir_when_required"></div>
          <div class="field"><label>once</label><select name="once_flag" id="edit_dir_once_flag" style="width:100%;"><option value="">-</option><option value="1">1</option></select></div>
          <div class="field"><label>applicability -> days (intervallo gg)</label><input type="number" name="interval_days" id="edit_dir_interval_days" min="0"></div>
          <div class="field"><label>applicability -> houres (intervallo h:mm)</label><input type="text" name="interval_hm" id="edit_dir_interval_hm" placeholder="0:00"></div>
          <div class="field"><label>applied -> days (data esecuzione)</label><input type="date" name="applied_date" id="edit_dir_applied_date"></div>
          <div class="field"><label>applied -> houres (ore esecuzione h:mm)</label><input type="text" name="applied_hm" id="edit_dir_applied_hm" placeholder="0:00"></div>
          <div class="field"><label>Tipo Link Principale</label><select name="link_type" id="edit_dir_link_type" style="width:100%;"><option value="url">URL Esterno</option><option value="nas_file">File su NAS</option></select></div>
          <div class="field"><label>URL / File NAS</label><input type="text" name="link_target" id="edit_dir_link_target"></div>
          {% if is_ad %}
          <div class="field"><label>File EASA su NAS</label><input type="text" name="easa_link" id="edit_dir_easa_link"></div>
          <div class="field"><label>File SB su NAS</label><input type="text" name="sb_link" id="edit_dir_sb_link"></div>
          {% endif %}
          <div class="field" style="grid-column:1 / -1;"><label>NOTE</label><input type="text" name="notes" id="edit_dir_notes"></div>
        </div>
        <div style="margin-top:14px;display:flex;gap:10px;">
          <button type="submit">Salva Modifiche</button>
          <button type="button" onclick="closeEditDir()" style="background:#6b7280;">Annulla</button>
        </div>
      </form>
    </div>
  </div>

  <script>
    const DIR_DATA = {{ dir_rows|tojson }};
    const DIR_IS_AD = {{ 'true' if is_ad else 'false' }};
    function toggleDirPanel(id) {
      const el = document.getElementById(id);
      if (!el) return;
      el.style.display = (el.style.display === 'none' || !el.style.display) ? 'block' : 'none';
    }
    function filterDirTable() {
      const q = (document.getElementById('dir_search_input').value || '').toLowerCase().trim();
      const st = document.getElementById('dir_status_filter').value;
      const rows = document.querySelectorAll('#directives_unified_table tbody tr.dir-row');
      let vis = 0;
      rows.forEach(tr => {
        const hay = tr.getAttribute('data-search') || '';
        const isExcl = tr.getAttribute('data-excluded') === '1';
        const isIfReq = tr.getAttribute('data-ifreq') === '1';
        const isApplied = tr.getAttribute('data-applied') === '1';
        const isDue = tr.getAttribute('data-due') === '1';
        let ok = !q || hay.includes(q);
        if (ok && st === 'APPLICABLE') ok = !isExcl;
        else if (ok && st === 'EXCLUDED') ok = isExcl;
        else if (ok && st === 'IF_REQ') ok = isIfReq;
        else if (ok && st === 'APPLIED') ok = isApplied;
        else if (ok && st === 'DUE') ok = isDue;
        tr.style.display = ok ? '' : 'none';
        if (ok) vis++;
      });
      const cntEl = document.getElementById('dir_visible_count');
      if (cntEl) cntEl.textContent = vis;
    }
    function openEditDir(id) {
      const s = DIR_DATA.find(x => x.id === id);
      if (!s) return;
      document.getElementById('edit_dir_id').value = s.id;
      document.getElementById('edit_dir_id_lbl').textContent = s.id;
      document.getElementById('edit_dir_number').value = s.number || '';
      document.getElementById('edit_dir_issue_date').value = s.issue_date || '';
      document.getElementById('edit_dir_title').value = s.title || '';
      document.getElementById('edit_dir_none_reason').value = s.none_reason || '';
      document.getElementById('edit_dir_when_required').value = s.wr_flag || '';
      document.getElementById('edit_dir_once_flag').value = s.once_flag || '';
      document.getElementById('edit_dir_interval_days').value = s.int_days_val !== '' ? s.int_days_val : '';
      document.getElementById('edit_dir_interval_hm').value = s.int_hm_val || '';
      document.getElementById('edit_dir_applied_date').value = s.applied_date || '';
      document.getElementById('edit_dir_applied_hm').value = s.applied_hm_input || '';
      document.getElementById('edit_dir_link_type').value = s.link_type || (DIR_IS_AD ? 'url' : 'nas_file');
      document.getElementById('edit_dir_link_target').value = s.link_target || '';
      document.getElementById('edit_dir_notes').value = s.notes || '';
      if (DIR_IS_AD) {
        const eRef = document.getElementById('edit_dir_easa_ref');
        const sRef = document.getElementById('edit_dir_sb_ref');
        const eLnk = document.getElementById('edit_dir_easa_link');
        const sLnk = document.getElementById('edit_dir_sb_link');
        if (eRef) eRef.value = s.easa_ref || '';
        if (sRef) sRef.value = s.sb_ref || '';
        if (eLnk) eLnk.value = s.easa_link || '';
        if (sLnk) sLnk.value = s.sb_link || '';
      }
      document.getElementById('editDirModal').style.display = 'flex';
    }
    function closeEditDir() { document.getElementById('editDirModal').style.display = 'none'; }
    let currentDirSortField = 'default', currentDirSortDir = 'asc';
    const dirCollatorNat = new Intl.Collator('it', { numeric: true, sensitivity: 'base' });
    function toggleDirSort(field) {
      if (currentDirSortField === field) currentDirSortDir = (currentDirSortDir === 'asc') ? 'desc' : 'asc';
      else { currentDirSortField = field; currentDirSortDir = 'asc'; }
      const sel = document.getElementById('dir_sort_select');
      if (sel) {
        const val = currentDirSortField + ':' + currentDirSortDir;
        if ([...sel.options].some(o => o.value === val)) sel.value = val;
      }
      sortDirTable(currentDirSortField, currentDirSortDir);
    }
    function applyDirSortFromSelect() {
      const sel = document.getElementById('dir_sort_select');
      if (!sel) return;
      const parts = sel.value.split(':');
      currentDirSortField = parts[0] || 'default';
      currentDirSortDir = parts[1] || 'asc';
      sortDirTable(currentDirSortField, currentDirSortDir);
    }
    function sortDirTable(field, dir) {
      const tbody = document.querySelector('#directives_unified_table tbody');
      if (!tbody) return;
      const rows = Array.from(tbody.querySelectorAll('tr.dir-row'));
      const mult = (dir === 'desc') ? -1 : 1;
      rows.sort((a, b) => {
        if (field === 'default') return (parseInt(a.getAttribute('data-idx') || '0', 10) - parseInt(b.getAttribute('data-idx') || '0', 10));
        const va = (a.getAttribute('data-' + field) || '').trim();
        const vb = (b.getAttribute('data-' + field) || '').trim();
        if (!va && !vb) return 0;
        if (!va) return 1;
        if (!vb) return -1;
        return mult * dirCollatorNat.compare(va, vb);
      });
      rows.forEach(r => tbody.appendChild(r));
      ['number', 'date', 'title'].forEach(f => {
        const ind = document.getElementById('dir_sort_ind_' + f);
        if (!ind) return;
        ind.textContent = (f === field) ? ((dir === 'asc') ? '▲' : '▼') : '↕';
      });
      if (typeof syncStickyTwoRowHeaders === 'function') syncStickyTwoRowHeaders();
    }
  </script>

  {% elif tab == 'work_order' %}
  <div class="section no-print">
    <h2>Genera e Aggiorna Work Order</h2>
    <form method="post" action="{{ url_for('generate_work_order') }}" id="wo_builder_form">
      <div class="form-row" style="margin-bottom:14px;">
        <div class="form-col"><label>Numero WO</label><input type="text" name="wo_number" value="{{ wo_ctx.wo_number }}" required size="12"></div>
        <div class="form-col"><label>Data</label><input type="date" name="wo_date" value="{{ wo_ctx.wo_date }}" required></div>
        <div class="form-col"><label>Luogo</label><input type="text" name="wo_location" value="{{ wo_ctx.wo_location }}" size="10"></div>
        <div class="form-col"><label>Pilota Proprietario</label><input type="text" name="wo_owner" value="{{ wo_ctx.wo_owner }}" size="22"></div>
        <div class="form-col"><label>Preparato da</label><input type="text" name="wo_prepared_by" value="{{ wo_ctx.wo_prepared_by }}" size="24"></div>
        <div class="form-col"><label>Riferimento / Firma</label><input type="text" name="wo_sign_ref" value="{{ wo_ctx.wo_sign_ref }}" size="18"></div>
      </div>

      <div style="border:1px solid #cbd5e1;border-radius:6px;padding:12px;background:#f8fafc;margin-bottom:14px;">
        <h3 style="margin-top:0;font-size:14px;">Voci in Scadenza Oltre / Entro una Data Selezionata</h3>
        <div class="form-row" style="align-items:center;">
          <label style="display:flex;align-items:center;gap:6px;font-size:13px;font-weight:bold;cursor:pointer;">
            <input type="checkbox" id="wo_include_until_cb" name="wo_include_until" value="1" {{ 'checked' if wo_ctx.include_until == '1' else '' }}>
            <span>Vuoi inserire anche le voci che scadono entro la data selezionata (ricalcolando le scadenze)?</span>
          </label>
          <div class="form-col"><label>Data limite scadenze</label><input type="date" name="wo_until_date" value="{{ wo_ctx.until_date }}"></div>
          <div class="form-col"><button type="submit" name="wo_action" value="recalc" style="background:#7c3aed;">Ricalcola Scadenze</button></div>
        </div>
      </div>

      <div style="border:1px solid #d1d5db;border-radius:6px;padding:12px;background:#fafafa;margin-bottom:14px;">
        <h3 style="margin-top:0;font-size:14px;">Operazioni Straordinarie (opzionali)</h3>
        <div class="form-row">
          <div class="form-col"><label>ATA</label><input type="text" id="wo_extra_ata" placeholder="Es. 23-60" size="8"></div>
          <div class="form-col"><label>Componente / Specifica</label><input type="text" id="wo_extra_comp" placeholder="Es. STATIC DISCHARGER" size="26"></div>
          <div class="form-col"><label>Tipo</label><input type="text" id="wo_extra_tipo" placeholder="Es. CHECK" size="16"></div>
          <div class="form-col"><label>Stato (Scad. Data / Ore)</label><input type="text" id="wo_extra_stato" placeholder="Es. Scad: 2026-12-31" size="18"></div>
          <div class="form-col"><button type="button" onclick="addExtraWoRow()" style="background:#0f766e;">+ Aggiungi Voce</button></div>
        </div>
        <div id="wo_extra_list" style="margin-top:10px;">
          {% for ex in wo_ctx.extra_items %}
          <div class="wo-extra-item" style="display:flex;gap:8px;align-items:center;margin-bottom:6px;background:#fff;padding:6px 8px;border:1px solid #cbd5e1;border-radius:4px;">
            <input type="text" name="extra_ata" value="{{ ex.ata }}" size="8" placeholder="ATA">
            <input type="text" name="extra_comp" value="{{ ex.comp }}" size="26" placeholder="Componente">
            <input type="text" name="extra_tipo" value="{{ ex.tipo }}" size="16" placeholder="Tipo">
            <input type="text" name="extra_stato" value="{{ ex.stato or '' }}" size="18" placeholder="Stato">
            <button type="button" class="btn-del" onclick="this.parentElement.remove()">X</button>
          </div>
          {% endfor %}
        </div>
      </div>

      <div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin-bottom:10px;">
        <button type="button" onclick="woOnlyExpired()" style="background:#0f766e;padding:5px 10px;font-size:12px;">Seleziona voci incluse</button>
        <button type="button" onclick="woSelectAll(false)" style="background:#6b7280;padding:5px 10px;font-size:12px;">Deseleziona tutte</button>
        <select id="wo_show_mode" onchange="filterWoCandidates()">
          <option value="EXPIRED_ONLY" selected>Mostra voci scadute / entro data</option>
          <option value="ALL">Mostra tutte le voci</option>
        </select>
        <input type="text" id="wo_filter_txt" onkeyup="filterWoCandidates()" placeholder="Filtra testo..." size="22">
      </div>

      <div class="scroll" style="max-height:300px;border:1px solid #d1d5db;border-radius:6px;margin-bottom:14px;">
        <table id="wo_candidates_table">
          <thead>
            <tr>
              <th style="width:42px;">SEL.</th>
              <th>SEZIONE</th>
              <th>ATA</th>
              <th>RIF.</th>
              <th>COMPONENTE / SPECIFICA</th>
              <th>TIPO</th>
              <th>STATO (SCAD. DATA / ORE)</th>
            </tr>
          </thead>
          <tbody>
            {% for c in wo_candidates %}
            <tr class="wo-cand-row"
                data-due="{{ '1' if c.is_due else '0' }}"
                data-search="{{ (c.group_label or '')|lower }} {{ (c.ata or '')|lower }} {{ (c.code or '')|lower }} {{ (c.title or '')|lower }} {{ (c.stato_scadenza or '')|lower }}">
              <td>
                <input type="checkbox" class="wo-cb" name="selected_uids" value="{{ c.uid }}"
                       data-due="{{ '1' if c.is_due else '0' }}"
                       {{ 'checked' if c.uid in wo_ctx.selected_uids else '' }}>
              </td>
              <td>{{ c.group_label }}</td>
              <td><input type="text" name="ata_{{ c.uid }}" value="{{ wo_ctx.overrides.get(c.uid, {}).get('ata', c.ata) }}" style="width:66px;padding:3px 5px;font-size:12px;"></td>
              <td><strong>{{ c.code }}</strong></td>
              <td>{{ c.title }}</td>
              <td><input type="text" name="tipo_{{ c.uid }}" value="{{ wo_ctx.overrides.get(c.uid, {}).get('tipo', c.action_type) }}" style="width:140px;padding:3px 5px;font-size:12px;"></td>
              <td><input type="text" name="stato_{{ c.uid }}" value="{{ wo_ctx.overrides.get(c.uid, {}).get('stato', c.stato_scadenza) }}" style="width:170px;padding:3px 5px;font-size:12px;"></td>
            </tr>
            {% endfor %}
          </tbody>
        </table>
      </div>

      <div style="display:flex;gap:10px;flex-wrap:wrap;">
        <button type="submit" name="wo_action" value="update">Aggiorna Ordine di Lavoro</button>
        <button type="submit" formaction="{{ url_for('export_work_order_docx') }}" style="background:#0f766e;">Scarica Word (.docx)</button>
        <button type="button" onclick="window.print()" style="background:#374151;">Stampa / Salva PDF</button>
      </div>
    </form>
  </div>

  <div id="wo_printable_sheet" class="wo-sheet">
    <div class="wo-top-grid">
      <div class="wo-top-left">
        <div class="wo-ac-type">{{ counters.cfg.aircraft_type or 'Glasair III' }}</div>
        <div class="wo-ac-reg">{{ counters.cfg.registration or 'I-SKRD' }}</div>
      </div>
      <div class="wo-top-mid">
        <div class="wo-doc-title">ORDINE DI LAVORO</div>
        <div class="wo-pilot-box">
          <div class="wo-pilot-lbl">PILOTA PROPRIETARIO</div>
          <div class="wo-pilot-name">{{ wo_ctx.wo_owner }}</div>
        </div>
      </div>
      <table class="wo-top-right-tbl">
        <tr><td>Numero</td><td>{{ wo_ctx.wo_number }}</td></tr>
        <tr><td>Data:</td><td>{{ fmt_dmy(wo_ctx.wo_date_disp) }}</td></tr>
        <tr><td>Luogo</td><td>{{ wo_ctx.wo_location }}</td></tr>
      </table>
    </div>

    <table class="wo-counters-table">
      <thead>
        <tr>
          <th style="width:78px;"></th>
          <th style="width:94px;"></th>
          <th>TIPO</th>
          <th>S/N</th>
          <th>MARCHE</th>
          <th>ORE DUR</th>
          <th>ORE TOT</th>
        </tr>
      </thead>
      <tbody>
        <tr>
          <td><strong>CELLULA</strong></td>
          <td></td>
          <td>{{ counters.cfg.aircraft_type or 'Glasair III' }}</td>
          <td>{{ counters.cfg.kit_number or '-' }}</td>
          <td>{{ counters.cfg.registration or 'I-SKRD' }}</td>
          <td>{{ fmt_hm_input(counters.airframe_min) }}</td>
          <td>{{ fmt_hm_input(counters.airframe_min) }}</td>
        </tr>
        <tr>
          <td><strong>MOTORE</strong></td>
          <td>{{ counters.cfg.engine_make or 'LYCOMING' }}</td>
          <td>{{ counters.cfg.engine_model or 'IO-540-K1G5' }}</td>
          <td>{{ counters.cfg.engine_serial or '-' }}</td>
          <td></td>
          <td>{{ fmt_hm_input(counters.engine_tsoh_min) }}</td>
          <td>{{ fmt_hm_input(counters.engine_tosn_min) }}</td>
        </tr>
        <tr>
          <td><strong>ELICA</strong></td>
          <td>{{ counters.cfg.prop_make or 'HARTZELL' }}</td>
          <td>{{ counters.cfg.prop_model or 'HC-C2YK-1BF/F8475J-4' }}</td>
          <td>{{ counters.cfg.prop_serial or '-' }}</td>
          <td></td>
          <td>{{ fmt_hm_input(counters.prop_tsoh_min) }}</td>
          <td>{{ fmt_hm_input(counters.prop_tsoh_min) }}</td>
        </tr>
      </tbody>
    </table>

    <table class="wo-ops-table">
      <thead>
        <tr>
          <th style="width:72px;">ATA</th>
          <th>COMPONENTE / SPECIFICA RICHIESTA</th>
          <th style="width:155px;">TIPO</th>
          <th style="width:165px;">STATO</th>
        </tr>
      </thead>
      <tbody>
        <tr class="wo-banner-row">
          <td></td>
          <td class="wo-desc-cell">DESCRIZIONE DELLE OPERAZIONI RICHIESTE</td>
          <td></td>
          <td></td>
        </tr>
        {% for grp_key, grp_title in [('SCADENZE', 'SCADENZE'), ('STRAORDINARIE', 'OPERAZIONI STRAORDINARIE'), ('GLASAIR_AD_SB', 'GLASAIR AD SB'), ('LYCOMING_AD_SB', 'LYCOMING AD SB'), ('PROPELLER_AD_SB', 'PROPELLER AD SB')] %}
          {% set g_rows = wo_sheet_groups.get(grp_key, []) %}
          {% if g_rows|length > 0 %}
          <tr class="wo-group-row">
            <td></td>
            <td class="wo-desc-cell">{{ grp_title }}</td>
            <td></td>
            <td></td>
          </tr>
          {% for r in g_rows %}
          <tr>
            <td>{{ r.ata }}</td>
            <td class="wo-desc-cell">{% if r.code and not r.code.startswith('#') %}{{ r.code }} {% endif %}{{ r.title }}</td>
            <td>{{ r.tipo }}</td>
            <td>{{ r.stato }}</td>
          </tr>
          {% endfor %}
          {% endif %}
        {% endfor %}
      </tbody>
    </table>

    <div class="wo-footer-sign">
      <div>PREPARATO DA: {{ wo_ctx.wo_prepared_by }} ({{ wo_ctx.wo_sign_ref }})</div>
      <div>{{ wo_ctx.wo_number }}</div>
    </div>
  </div>

  <script>
    function addExtraWoRow() {
      const ata = (document.getElementById('wo_extra_ata').value || '').trim();
      const comp = (document.getElementById('wo_extra_comp').value || '').trim();
      const tipo = (document.getElementById('wo_extra_tipo').value || '').trim();
      const stato = (document.getElementById('wo_extra_stato').value || '').trim();
      if (!comp) return;
      const box = document.getElementById('wo_extra_list');
      const div = document.createElement('div');
      div.className = 'wo-extra-item';
      div.style.cssText = 'display:flex;gap:8px;align-items:center;margin-bottom:6px;background:#fff;padding:6px 8px;border:1px solid #cbd5e1;border-radius:4px;';
      div.innerHTML = `<input type="text" name="extra_ata" value="${ata.replace(/"/g, '&quot;')}" size="8" placeholder="ATA">
        <input type="text" name="extra_comp" value="${comp.replace(/"/g, '&quot;')}" size="26" placeholder="Componente">
        <input type="text" name="extra_tipo" value="${tipo.replace(/"/g, '&quot;')}" size="16" placeholder="Tipo">
        <input type="text" name="extra_stato" value="${stato.replace(/"/g, '&quot;')}" size="18" placeholder="Stato">
        <button type="button" class="btn-del" onclick="this.parentElement.remove()">X</button>`;
      box.appendChild(div);
      document.getElementById('wo_extra_ata').value = '';
      document.getElementById('wo_extra_comp').value = '';
      document.getElementById('wo_extra_tipo').value = '';
      document.getElementById('wo_extra_stato').value = '';
    }
    function woSelectAll(state) {
      document.querySelectorAll('.wo-cb').forEach(cb => { cb.checked = state; });
    }
    function woOnlyExpired() {
      document.querySelectorAll('.wo-cb').forEach(cb => {
        cb.checked = (cb.getAttribute('data-due') === '1');
      });
    }
    function filterWoCandidates() {
      const mode = (document.getElementById('wo_show_mode') || { value: 'EXPIRED_ONLY' }).value;
      const q = (document.getElementById('wo_filter_txt').value || '').toLowerCase().trim();
      document.querySelectorAll('#wo_candidates_table tbody tr.wo-cand-row').forEach(tr => {
        const isDue = tr.getAttribute('data-due') === '1';
        const hay = tr.getAttribute('data-search') || '';
        const modeOk = (mode === 'ALL') || isDue;
        const txtOk = !q || hay.includes(q);
        tr.style.display = (modeOk && txtOk) ? '' : 'none';
      });
    }
    window.addEventListener('DOMContentLoaded', filterWoCandidates);
  </script>

  {% elif tab == 'preventive_maintenance' %}
  <div class="section">
    <h2>Aggiornamento DB — Riepilogo Ultimi Aggiornamenti</h2>
    <div class="grid" style="margin-bottom:6px;">
      <div class="card" style="border-left:4px solid #1d4ed8;">
        <div class="lbl">Ultimo Volo Inserito (Telemetria)</div>
        <div class="val" style="font-size:17px;">{{ pm_data.last_flight_dt }}</div>
        <div class="subval">Totale voli in DB: <strong>{{ pm_data.telemetry|length }}</strong></div>
      </div>
      <div class="card {{ pm_data.last_oil_color }}" style="border-left:4px solid #0f766e;">
        <div class="lbl">Ultima Analisi Olio Inserita</div>
        <div class="val" style="font-size:17px;">{{ pm_data.last_oil_dt }}</div>
        <div class="subval">Totale analisi in DB: <strong>{{ pm_data.oil_analyses|length }}</strong></div>
      </div>
      <div class="card {{ pm_data.last_comp_color }}" style="border-left:4px solid #7c3aed;">
        <div class="lbl">Ultima Compressione Cilindri</div>
        <div class="val" style="font-size:17px;">{{ pm_data.last_comp_dt }}</div>
        <div class="subval">Totale rilievi in DB: <strong>{{ pm_data.compression_tests|length }}</strong></div>
      </div>
    </div>
  </div>

  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;margin-bottom:8px;">
      <h2 style="margin:0;">1. Aggiornamento Dati Volo (Log CSV / Archivio)</h2>
    </div>
    <div class="sub">Importa i parametri motore e di contesto dai log di volo (singolo file CSV oppure archivio multiplo CSV / ZIP).</div>
    <div class="two-col">
      <div class="box" style="border-left:4px solid #1d4ed8;">
        <h3>Opzione 1 — Volo Singolo (1 file CSV)</h3>
        <form method="post" action="{{ url_for('import_pm_g3x_single') }}" enctype="multipart/form-data" class="form-row">
          <div class="form-col">
            <label>Seleziona file CSV del singolo volo</label>
            <input type="file" name="g3x_single_csv" accept=".csv" required>
          </div>
          <div class="form-col">
            <button type="submit">Importa Volo Singolo</button>
          </div>
        </form>
      </div>

      <div class="box" style="border-left:4px solid #0f766e;">
        <h3>Opzione 2 — Serie di Voli (Più CSV o Archivio .ZIP)</h3>
        <form method="post" action="{{ url_for('import_pm_g3x_batch') }}" enctype="multipart/form-data">
          <div class="form-row">
            <div class="form-col">
              <label>Seleziona più file .CSV oppure un archivio .ZIP</label>
              <input type="file" name="g3x_archive_files" accept=".csv,.zip" multiple required>
            </div>
            <div class="form-col">
              <label style="display:flex;align-items:center;gap:6px;cursor:pointer;">
                <input type="checkbox" name="skip_duplicates" value="1" checked>
                <span>Salta file già importati</span>
              </label>
            </div>
            <div class="form-col">
              <button type="submit" style="background:#0f766e;">Importa Serie di Voli</button>
            </div>
          </div>
        </form>
      </div>
    </div>
  </div>

  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;margin-bottom:8px;">
      <h2 style="margin:0;">2. Analisi Olio Motore &amp; Compressione Cilindri</h2>
    </div>
    <div class="sub">Inserisci i certificati di analisi olio e i rilievi compressione cilindri; gli eventuali file allegati vengono salvati e registrati nell'archivio documenti.</div>

    <div class="two-col">
      <div class="box" style="border-left:4px solid #1d4ed8;">
        <h3>Analisi Olio Motore</h3>
        <form method="post" action="{{ url_for('add_pm_oil_analysis') }}" enctype="multipart/form-data">
          <div class="form-row">
            <div class="form-col"><label>N° Analisi</label><input type="text" name="analysis_no" placeholder="Es. 26/0004" size="10"></div>
            <div class="form-col"><label>Data Analisi</label><input type="date" name="sample_date" value="{{ today }}" required></div>
            <div class="form-col"><label>Lubrificante / Campione</label><input type="text" name="lubricant" placeholder="Es. Shell W 15W50" size="18"></div>
          </div>
          <div class="form-row" style="margin-top:8px;">
            <div class="form-col"><label>Visc. 100°C (cSt)</label><input type="text" name="visc_100c" placeholder="19.07" size="7"></div>
            <div class="form-col"><label>Visc. 40°C (cSt)</label><input type="text" name="visc_40c" placeholder="151.86" size="7"></div>
            <div class="form-col"><label>Indice Visc.</label><input type="text" name="visc_index" placeholder="143" size="6"></div>
            <div class="form-col"><label>Densità 15°C</label><input type="text" name="density_15c" placeholder="0.870" size="7"></div>
          </div>
          <div class="form-row" style="margin-top:8px;">
            <div class="form-col"><label>Fe (ppm)</label><input type="text" name="fe_ppm" placeholder="36" size="6"></div>
            <div class="form-col"><label>Cu (ppm)</label><input type="text" name="cu_ppm" placeholder="71" size="6"></div>
            <div class="form-col"><label>Pb (ppm)</label><input type="text" name="pb_ppm" placeholder="4789" size="7"></div>
            <div class="form-col"><label>Al (ppm)</label><input type="text" name="al_ppm" placeholder="14" size="6"></div>
            <div class="form-col"><label>Cr (ppm)</label><input type="text" name="cr_ppm" placeholder="5" size="6"></div>
            <div class="form-col"><label>Si (ppm)</label><input type="text" name="si_ppm" placeholder="12" size="6"></div>
          </div>
          <div class="form-row" style="margin-top:8px;">
            <div class="form-col"><label>P (ppm)</label><input type="text" name="p_ppm" placeholder="1648" size="6"></div>
            <div class="form-col"><label>Ca (ppm)</label><input type="text" name="ca_ppm" placeholder="21" size="6"></div>
            <div class="form-col"><label>Zn (ppm)</label><input type="text" name="zn_ppm" placeholder="44" size="6"></div>
            <div class="form-col"><label>Mg (ppm)</label><input type="text" name="mg_ppm" placeholder="27" size="6"></div>
          </div>
          <div class="field" style="margin-top:8px;"><label>Esito / Note Laboratorio</label><input type="text" name="lab_notes" placeholder="Es. Viscosità nella norma, Cu e Fe in aumento, Pb elevato"></div>
          <div class="field"><label>File Certificato / Report (PDF / Immagine)</label><input type="file" name="oil_doc_file" accept=".pdf,.png,.jpg,.jpeg"></div>
          <button type="submit">Salva Analisi Olio</button>
        </form>
      </div>

      <div class="box" style="border-left:4px solid #0f766e;">
        <h3>Compressione Cilindri</h3>
        <form method="post" action="{{ url_for('add_pm_compression_test') }}" enctype="multipart/form-data">
          <div class="form-row">
            <div class="form-col"><label>Data Rilievo</label><input type="date" name="test_date" value="{{ today }}" required></div>
            <div class="form-col"><label>Luogo</label><input type="text" name="location" placeholder="Es. Mazzè LIFM" size="13"></div>
            <div class="form-col"><label>WO Rif.</label><input type="text" name="wo_ref" placeholder="Es. WO 03-2026" size="12"></div>
          </div>
          <div class="form-row" style="margin-top:8px;">
            <div class="form-col"><label>Cyl 1 (/80)</label><input type="text" name="cyl1_psi" placeholder="79" size="5" required></div>
            <div class="form-col"><label>Cyl 2 (/80)</label><input type="text" name="cyl2_psi" placeholder="79" size="5" required></div>
            <div class="form-col"><label>Cyl 3 (/80)</label><input type="text" name="cyl3_psi" placeholder="76" size="5" required></div>
            <div class="form-col"><label>Cyl 4 (/80)</label><input type="text" name="cyl4_psi" placeholder="78" size="5" required></div>
            <div class="form-col"><label>Cyl 5 (/80)</label><input type="text" name="cyl5_psi" placeholder="79" size="5" required></div>
            <div class="form-col"><label>Cyl 6 (/80)</label><input type="text" name="cyl6_psi" placeholder="75" size="5" required></div>
          </div>
          <div class="field" style="margin-top:8px;"><label>Note / Esito Test</label><input type="text" name="notes" placeholder="Es. PASS — rilievo valvole/fasce"></div>
          <div class="field"><label>File Scheda Compressione (PDF / Immagine)</label><input type="file" name="comp_doc_file" accept=".pdf,.png,.jpg,.jpeg"></div>
          <div style="font-size:11.5px;color:#4b5563;margin-bottom:6px;">Le ore motore vengono ricavate automaticamente dal database in base alla data del rilievo.</div>
          <button type="submit" style="background:#0f766e;">Salva Compressione Cilindri</button>
        </form>
      </div>
    </div>
  </div>

  <div class="section">
    <h2>3. Tutti i Dati Inseriti nel Database</h2>
    <div style="display:flex;flex-wrap:wrap;gap:8px;margin-bottom:12px;">
      <button type="button" onclick="showDbView('db_view_flights')" style="background:#1d4ed8;">Voli / Telemetria ({{ pm_data.telemetry|length }})</button>
      <button type="button" onclick="showDbView('db_view_oil')" style="background:#0f766e;">Analisi Olio ({{ pm_data.oil_analyses|length }})</button>
      <button type="button" onclick="showDbView('db_view_comp')" style="background:#7c3aed;">Compressione Cilindri ({{ pm_data.compression_tests|length }})</button>
    </div>

    <div id="db_view_flights">
      <h3>Tutti i Voli Importati ({{ pm_data.telemetry|length }} record)</h3>
      <div class="scroll" style="max-height:460px;">
        <table>
          <thead>
            <tr><th>ID</th><th>Data Volo</th><th>Ora Decollo</th><th>Aeroporto Partenza</th><th>Aeroporto Arrivo</th><th>File</th><th></th></tr>
          </thead>
          <tbody>
            {% for row in pm_data.telemetry %}
            {% set ra_parts = (row.recorded_at or '').split(' ') %}
            {% set f_dt = ra_parts[0] if ra_parts|length > 0 and ra_parts[0] else '-' %}
            {% set f_to = ra_parts[1] if ra_parts|length > 1 and ra_parts[1] else '-' %}
            <tr>
              <td>{{ row.id }}</td>
              <td style="white-space:nowrap;"><strong>{{ fmt_dmy(f_dt) }}</strong></td>
              <td style="white-space:nowrap;"><strong>{{ fmt_hhmm(f_to) }}</strong></td>
              <td><strong>{{ row.from_icao or '-' }}</strong></td>
              <td><strong>{{ row.to_icao or '-' }}</strong></td>
              <td>{{ row.source_file or '-' }}</td>
              <td>
                <form method="post" action="{{ url_for('delete_pm_item', table_name='pm_telemetry_logs', item_id=row.id) }}" onsubmit="return confirm('Eliminare questa rilevazione?');" style="display:inline;">
                  <button type="submit" class="btn-del">X</button>
                </form>
              </td>
            </tr>
            {% else %}
            <tr><td colspan="7">Nessun volo importato nel database.</td></tr>
            {% endfor %}
          </tbody>
        </table>
      </div>
    </div>

    <div id="db_view_oil" style="display:none;">
      <h3>Tutte le Analisi Olio Inserite ({{ pm_data.oil_analyses|length }} record)</h3>
      <div class="scroll" style="max-height:460px;">
        <table>
          <thead>
            <tr><th>ID</th><th>N° Analisi</th><th>Data</th><th>Lubrificante</th><th>Visc. 100/40°C</th><th>IV / Dens.</th><th>Fe / Cu / Pb</th><th>Al / Cr / Si</th><th>P / Ca / Zn / Mg</th><th>Note</th><th>Doc</th><th></th></tr>
          </thead>
          <tbody>
            {% for a in pm_data.oil_analyses %}
            <tr>
              <td>{{ a.id }}</td>
              <td><strong>{{ a.analysis_no or '-' }}</strong></td>
              <td style="white-space:nowrap;">{{ fmt_dmy(a.sample_date) }}</td>
              <td>{{ a.lubricant or '-' }}</td>
              <td>{{ a.visc_100c if a.visc_100c is not none else '-' }} / {{ a.visc_40c if a.visc_40c is not none else '-' }}</td>
              <td>{{ a.visc_index if a.visc_index is not none else '-' }} / {{ a.density_15c if a.density_15c is not none else '-' }}</td>
              <td>{{ a.fe_ppm if a.fe_ppm is not none else '-' }} / {{ a.cu_ppm if a.cu_ppm is not none else '-' }} / {{ a.pb_ppm if a.pb_ppm is not none else '-' }}</td>
              <td>{{ a.al_ppm if a.al_ppm is not none else '-' }} / {{ a.cr_ppm if a.cr_ppm is not none else '-' }} / {{ a.si_ppm if a.si_ppm is not none else '-' }}</td>
              <td>{{ a.p_ppm if a.p_ppm is not none else '-' }} / {{ a.ca_ppm if a.ca_ppm is not none else '-' }} / {{ a.zn_ppm if a.zn_ppm is not none else '-' }} / {{ a.mg_ppm if a.mg_ppm is not none else '-' }}</td>
              <td>{{ a.lab_notes or '-' }}</td>
              <td>{% if a.doc_rel_path %}<a href="{{ url_for('serve_doc', rel_path=a.doc_rel_path) }}" target="_blank">File</a>{% else %}-{% endif %}</td>
              <td>
                <form method="post" action="{{ url_for('delete_pm_item', table_name='pm_oil_analyses', item_id=a.id) }}" onsubmit="return confirm('Eliminare questa analisi olio?');" style="display:inline;">
                  <button type="submit" class="btn-del">X</button>
                </form>
              </td>
            </tr>
            {% else %}
            <tr><td colspan="12">Nessuna analisi olio inserita.</td></tr>
            {% endfor %}
          </tbody>
        </table>
      </div>
    </div>

    <div id="db_view_comp" style="display:none;">
      <h3>Tutti i Rilievi Compressione Cilindri ({{ pm_data.compression_tests|length }} record)</h3>
      <div class="scroll" style="max-height:460px;">
        <table>
          <thead>
            <tr><th>ID</th><th>Data</th><th>Ore Motore (da DB)</th><th>Luogo / WO</th><th>Cyl 1</th><th>Cyl 2</th><th>Cyl 3</th><th>Cyl 4</th><th>Cyl 5</th><th>Cyl 6</th><th>Min / Diff</th><th>Esito</th><th>Doc</th><th></th></tr>
          </thead>
          <tbody>
            {% for c in pm_data.compression_tests %}
            <tr>
              <td>{{ c.id }}</td>
              <td style="white-space:nowrap;"><strong>{{ fmt_dmy(c.test_date) }}</strong></td>
              <td><strong>{{ c.engine_hm }}</strong></td>
              <td>{{ c.location or '-' }} {% if c.wo_ref %}({{ c.wo_ref }}){% endif %}</td>
              <td>{{ c.cyl1_psi if c.cyl1_psi is not none else '-' }}</td>
              <td>{{ c.cyl2_psi if c.cyl2_psi is not none else '-' }}</td>
              <td>{{ c.cyl3_psi if c.cyl3_psi is not none else '-' }}</td>
              <td>{{ c.cyl4_psi if c.cyl4_psi is not none else '-' }}</td>
              <td>{{ c.cyl5_psi if c.cyl5_psi is not none else '-' }}</td>
              <td>{{ c.cyl6_psi if c.cyl6_psi is not none else '-' }}</td>
              <td>{{ c.min_psi if c.min_psi is not none else '-' }} / {{ c.max_diff_psi if c.max_diff_psi is not none else '-' }}</td>
              <td>{{ c.test_outcome or '-' }}</td>
              <td>{% if c.doc_rel_path %}<a href="{{ url_for('serve_doc', rel_path=c.doc_rel_path) }}" target="_blank">File</a>{% else %}-{% endif %}</td>
              <td>
                <form method="post" action="{{ url_for('delete_pm_item', table_name='pm_compression_tests', item_id=c.id) }}" onsubmit="return confirm('Eliminare questo test compressione?');" style="display:inline;">
                  <button type="submit" class="btn-del">X</button>
                </form>
              </td>
            </tr>
            {% else %}
            <tr><td colspan="14">Nessun test compressione inserito.</td></tr>
            {% endfor %}
          </tbody>
        </table>
      </div>
    </div>
  </div>

  <script>
    function showDbView(viewId) {
      ['db_view_flights', 'db_view_oil', 'db_view_comp'].forEach(id => {
        const el = document.getElementById(id);
        if (el) el.style.display = (id === viewId) ? 'block' : 'none';
      });
    }
  </script>

  {% elif tab == 'pm_cht' %}
  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">Analisi Diagnostica CHT — Periodo &amp; Riepilogo</h2>
      <form method="post" action="{{ url_for('delete_pm_telemetry_by_date') }}" onsubmit="return confirm('Eliminare dal DB tutti i record di telemetria con data 04-09-2024 (2024-09-04)?');" style="display:inline;">
        <input type="hidden" name="target_date" value="2024-09-04">
        <button type="submit" style="background:#dc2626;padding:6px 11px;font-size:12px;">Elimina volo 04-09-2024 dal DB</button>
      </form>
    </div>
    <div class="sub">Confronto picchi in salita, crociera stabilizzata, delta cilindri / shock termici e trend rispetto alla baseline a parità di potenza e OAT (default: tutti i voli).</div>

    <form method="get" action="{{ url_for('index') }}" class="form-row" style="margin-bottom:14px;">
      <input type="hidden" name="mode" value="pm">
      <input type="hidden" name="tab" value="pm_cht">
      <div class="form-col">
        <label>Dalla data</label>
        <input type="date" name="cht_from" value="{{ cht_analysis.filter_from }}">
      </div>
      <div class="form-col">
        <label>Alla data</label>
        <input type="date" name="cht_to" value="{{ cht_analysis.filter_to }}">
      </div>
      <div class="form-col">
        <button type="submit">Applica Periodo</button>
      </div>
      <div class="form-col">
        <a href="{{ url_for('index', mode='pm', tab='pm_cht') }}" style="text-decoration:none;padding:7px 12px;background:#4b5563;color:#fff;border-radius:4px;font-weight:bold;font-size:13px;display:inline-block;">Tutti i Voli</a>
      </div>
    </form>

    <div class="grid" style="margin-bottom:6px;">
      <div class="card" style="border-left:4px solid #1d4ed8;">
        <div class="lbl">Numero Voli Analizzati</div>
        <div class="val">{{ cht_analysis.flights_count }}</div>
      </div>
      <div class="card" style="border-left:4px solid #0f766e;">
        <div class="lbl">Dalla Data</div>
        <div class="val">{{ fmt_dmy(cht_analysis.date_from) }}</div>
      </div>
      <div class="card" style="border-left:4px solid #7c3aed;">
        <div class="lbl">Alla Data</div>
        <div class="val">{{ fmt_dmy(cht_analysis.date_to) }}</div>
      </div>
    </div>
  </div>

  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">1. Confronto Picchi CHT in Salita (Cilindri 1–6)</h2>
      <div style="display:flex;gap:6px;align-items:center;">
        <button type="button" onclick="zoomDiag('climb', 0.75)" style="padding:4px 9px;font-size:12px;background:#374151;">Zoom +</button>
        <button type="button" onclick="zoomDiag('climb', 1.33)" style="padding:4px 9px;font-size:12px;background:#4b5563;">Zoom -</button>
        <button type="button" onclick="resetDiag('climb')" style="padding:4px 9px;font-size:12px;background:#1d4ed8;">Reset Zoom</button>
      </div>
    </div>
    <div class="sub">Asse X: date voli | Asse Y sinistro: °C | Asse Y destro: °F</div>
    <div id="cht_leg_climb" style="display:flex;flex-wrap:wrap;gap:14px;margin-bottom:10px;font-size:12.5px;font-weight:bold;"></div>
    <div style="width:100%;">
      <canvas id="cht_can_climb" height="360" style="width:100%;height:360px;display:block;border:1px solid #e5e7eb;border-radius:6px;background:#fff;cursor:grab;"></canvas>
    </div>
  </div>

  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">2. Valori CHT in Crociera Stabilizzata (Cilindri 1–6)</h2>
      <div style="display:flex;gap:6px;align-items:center;">
        <button type="button" onclick="zoomDiag('cruise', 0.75)" style="padding:4px 9px;font-size:12px;background:#374151;">Zoom +</button>
        <button type="button" onclick="zoomDiag('cruise', 1.33)" style="padding:4px 9px;font-size:12px;background:#4b5563;">Zoom -</button>
        <button type="button" onclick="resetDiag('cruise')" style="padding:4px 9px;font-size:12px;background:#1d4ed8;">Reset Zoom</button>
      </div>
    </div>
    <div class="sub">Asse X: date voli | Asse Y sinistro: °C | Asse Y destro: °F</div>
    <div id="cht_leg_cruise" style="display:flex;flex-wrap:wrap;gap:14px;margin-bottom:10px;font-size:12.5px;font-weight:bold;"></div>
    <div style="width:100%;">
      <canvas id="cht_can_cruise" height="360" style="width:100%;height:360px;display:block;border:1px solid #e5e7eb;border-radius:6px;background:#fff;cursor:grab;"></canvas>
    </div>
  </div>

  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">3. Velocità di Variazione / Shock Termici CHT (Salite &amp; Raffreddamento)</h2>
      <div style="display:flex;gap:6px;align-items:center;">
        <button type="button" onclick="zoomDiag('ds', 0.75)" style="padding:4px 9px;font-size:12px;background:#374151;">Zoom +</button>
        <button type="button" onclick="zoomDiag('ds', 1.33)" style="padding:4px 9px;font-size:12px;background:#4b5563;">Zoom -</button>
        <button type="button" onclick="resetDiag('ds')" style="padding:4px 9px;font-size:12px;background:#1d4ed8;">Reset Zoom</button>
      </div>
    </div>
    <div class="sub">Asse X: date voli | Asse Y sinistro: °C/min (Aumento max per salita / Raffreddamento max per discesa) | Asse Y destro: °F/min</div>
    <div id="cht_leg_ds" style="display:flex;flex-wrap:wrap;gap:14px;margin-bottom:10px;font-size:12.5px;font-weight:bold;"></div>
    <div style="width:100%;">
      <canvas id="cht_can_ds" height="360" style="width:100%;height:360px;display:block;border:1px solid #e5e7eb;border-radius:6px;background:#fff;cursor:grab;"></canvas>
    </div>
  </div>

  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">4. Trend CHT rispetto alla Baseline (a Parità di Potenza e OAT)</h2>
      <div style="display:flex;gap:10px;align-items:center;flex-wrap:wrap;">
        <label style="display:inline-flex;align-items:center;gap:6px;background:#f8fafc;border:1px solid #cbd5e1;border-radius:5px;padding:4px 9px;font-size:12px;font-weight:bold;color:#111827;cursor:pointer;">
          <input type="checkbox" id="trend_spike_filter_cb" onchange="onTrendFilterChange()">
          <span>Elimina picchi oltre ±</span>
          <input type="number" id="trend_spike_thresh_inp" value="20" min="1" max="150" step="1" onchange="onTrendFilterChange()" onclick="event.stopPropagation()" style="width:54px;padding:2px 5px;font-size:12px;text-align:center;">
          <span>°C dalla baseline</span>
        </label>
        <span id="trend_filter_badge" style="font-size:11.5px;color:#4b5563;font-weight:bold;"></span>
        <div style="display:flex;gap:6px;align-items:center;">
          <button type="button" onclick="zoomDiag('trend', 0.75)" style="padding:4px 9px;font-size:12px;background:#374151;">Zoom +</button>
          <button type="button" onclick="zoomDiag('trend', 1.33)" style="padding:4px 9px;font-size:12px;background:#4b5563;">Zoom -</button>
          <button type="button" onclick="resetDiag('trend')" style="padding:4px 9px;font-size:12px;background:#1d4ed8;">Reset Zoom</button>
        </div>
      </div>
    </div>
    <div class="sub">Asse X: date voli | Asse Y sinistro: °C | Asse Y destro: °F</div>
    <div id="cht_leg_trend" style="display:flex;flex-wrap:wrap;gap:14px;margin-bottom:10px;font-size:12.5px;font-weight:bold;"></div>
    <div style="width:100%;">
      <canvas id="cht_can_trend" height="360" style="width:100%;height:360px;display:block;border:1px solid #e5e7eb;border-radius:6px;background:#fff;cursor:grab;"></canvas>
    </div>
  </div>

  <script>
    (function() {
      const DIAG = {{ cht_analysis|tojson }};
      const CYL_COLORS = {
        c1: "#1d4ed8",
        c2: "#dc2626",
        c3: "#059669",
        c4: "#d97706",
        c5: "#7c3aed",
        c6: "#0891b2"
      };
      const CYL_NAMES = {
        c1: "Cilindro 1",
        c2: "Cilindro 2",
        c3: "Cilindro 3",
        c4: "Cilindro 4",
        c5: "Cilindro 5",
        c6: "Cilindro 6"
      };

      const ST = {
        climb: { xMin: 0, xMax: null, yMinC: null, yMaxC: null, baseMinC: 80, baseMaxC: 230, drag: false, lx: 0, ly: 0 },
        cruise: { xMin: 0, xMax: null, yMinC: null, yMaxC: null, baseMinC: 80, baseMaxC: 220, drag: false, lx: 0, ly: 0 },
        ds: { xMin: 0, xMax: null, yMinC: null, yMaxC: null, baseMinC: 0, baseMaxC: 45, drag: false, lx: 0, ly: 0 },
        trend: { xMin: 0, xMax: null, yMinC: null, yMaxC: null, baseMinC: 80, baseMaxC: 220, drag: false, lx: 0, ly: 0 }
      };

      function setLegend(elId, entries) {
        const el = document.getElementById(elId);
        if (!el) return;
        el.innerHTML = "";
        entries.forEach(ent => {
          const item = document.createElement("span");
          item.style.cssText = "display:inline-flex;align-items:center;gap:6px;padding:3px 8px;background:#f8fafc;border:1px solid #e5e7eb;border-radius:4px;";
          const sw = document.createElement("span");
          sw.style.cssText = `display:inline-block;width:14px;height:4px;background:${ent.color};border-radius:2px;`;
          const txt = document.createElement("span");
          txt.textContent = ent.label;
          txt.style.color = "#111827";
          item.appendChild(sw);
          item.appendChild(txt);
          el.appendChild(item);
        });
      }

      function computeBounds(vals, fallbackMin, fallbackMax, zeroFloor) {
        const clean = (vals || []).filter(v => typeof v === "number" && !Number.isNaN(v));
        if (!clean.length) return [fallbackMin, fallbackMax];
        let lo = zeroFloor ? 0 : Math.floor((Math.min(...clean) - 5) / 5) * 5;
        let hi = Math.ceil((Math.max(...clean) + 5) / 5) * 5;
        if (hi <= lo) hi = lo + 25;
        return [lo, hi];
      }

      function initState(key) {
        const st = ST[key];
        if (key === "climb") {
          const d = DIAG.climb_chart || { labels: [], cyls: {} };
          let v = [];
          ["c1","c2","c3","c4","c5","c6"].forEach(k => (d.cyls[k] || []).forEach(x => v.push(x)));
          const [lo, hi] = computeBounds(v, 80, 230, false);
          st.baseMinC = lo; st.baseMaxC = hi; st.yMinC = lo; st.yMaxC = hi;
          st.xMin = 0; st.xMax = Math.max(0, (d.labels || []).length - 1);
        } else if (key === "cruise") {
          const d = DIAG.cruise_chart || { labels: [], cyls: {} };
          let v = [];
          ["c1","c2","c3","c4","c5","c6"].forEach(k => (d.cyls[k] || []).forEach(x => v.push(x)));
          let [lo, hi] = computeBounds(v, 80, 220, false);
          // Ensure the 193 °C (380 °F) cruise attention threshold is visible when cruise temperatures are near it
          if (v.length && Math.max(...v) >= 165) {
            hi = Math.max(hi, 200);
          }
          st.baseMinC = lo; st.baseMaxC = hi; st.yMinC = lo; st.yMaxC = hi;
          st.xMin = 0; st.xMax = Math.max(0, (d.labels || []).length - 1);
        } else if (key === "ds") {
          const d = DIAG.delta_shock_chart || { labels: [], rise_c_min: [], drop_c_min: [] };
          const rArr = d.rise_c_min || [];
          const dArr = d.drop_c_min || [];
          const v = [...rArr, ...dArr, 30, -30];
          const [lo, hi] = computeBounds(v, -32, 32, false);
          st.baseMinC = Math.min(-32, lo);
          st.baseMaxC = Math.max(32, hi);
          st.yMinC = st.baseMinC;
          st.yMaxC = st.baseMaxC;
          st.xMin = 0; st.xMax = Math.max(0, (d.labels || []).length - 1);
        } else if (key === "trend") {
          const d = getFilteredTrendData();
          const v = [...(d.norm_c || []), ...(d.base_c || [])];
          const [lo, hi] = computeBounds(v, 80, 220, false);
          st.baseMinC = lo; st.baseMaxC = hi; st.yMinC = lo; st.yMaxC = hi;
          st.xMin = 0; st.xMax = Math.max(0, (d.labels || []).length - 1);
        }
      }

      function drawFrame(ctx, cssW, cssH, st, leftLabel, rightLabel, isDelta) {
        const padLeft = 72, padRight = 76, padTop = 22, padBottom = 56;
        const plotW = Math.max(120, cssW - padLeft - padRight);
        const plotH = Math.max(120, cssH - padTop - padBottom);

        ctx.fillStyle = "#fcfcfd";
        ctx.fillRect(padLeft, padTop, plotW, plotH);

        const ticks = 6;
        ctx.font = "11px Arial, sans-serif";
        for (let t = 0; t <= ticks; t++) {
          const frac = t / ticks;
          const valL = st.yMinC + (1 - frac) * (st.yMaxC - st.yMinC);
          const valR = isDelta ? (valL * 9) / 5 : (valL * 9) / 5 + 32;
          const y = padTop + frac * plotH;

          ctx.strokeStyle = "#e5e7eb";
          ctx.lineWidth = 1;
          ctx.beginPath(); ctx.moveTo(padLeft, y); ctx.lineTo(padLeft + plotW, y); ctx.stroke();

          ctx.fillStyle = "#111827"; ctx.textAlign = "right"; ctx.textBaseline = "middle";
          ctx.fillText(valL.toFixed(0) + (isDelta ? "" : " °C"), padLeft - 8, y);

          ctx.fillStyle = "#4b5563"; ctx.textAlign = "left"; ctx.textBaseline = "middle";
          ctx.fillText(valR.toFixed(0) + (isDelta ? "" : " °F"), padLeft + plotW + 8, y);
        }

        ctx.strokeStyle = "#374151"; ctx.lineWidth = 1.2;
        ctx.beginPath();
        ctx.moveTo(padLeft, padTop); ctx.lineTo(padLeft, padTop + plotH);
        ctx.lineTo(padLeft + plotW, padTop + plotH); ctx.lineTo(padLeft + plotW, padTop);
        ctx.stroke();

        ctx.save(); ctx.fillStyle = "#111827"; ctx.font = "bold 12px Arial, sans-serif"; ctx.textAlign = "center";
        ctx.translate(16, padTop + plotH / 2); ctx.rotate(-Math.PI / 2);
        ctx.fillText(leftLabel, 0, 0); ctx.restore();

        ctx.save(); ctx.fillStyle = "#374151"; ctx.font = "bold 12px Arial, sans-serif"; ctx.textAlign = "center";
        ctx.translate(cssW - 14, padTop + plotH / 2); ctx.rotate(Math.PI / 2);
        ctx.fillText(rightLabel, 0, 0); ctx.restore();

        ctx.fillStyle = "#111827"; ctx.font = "bold 12px Arial, sans-serif"; ctx.textAlign = "center";
        ctx.fillText("Data Volo", padLeft + plotW / 2, cssH - 10);

        return { padLeft, padTop, plotW, plotH };
      }

      function drawDateTicks(ctx, labels, st, padLeft, padTop, plotW, plotH) {
        if (!labels.length) return;
        const x0 = st.xMin, x1 = Math.max(st.xMin + 0.0001, st.xMax);
        const xPos = idx => (labels.length === 1) ? (padLeft + plotW / 2) : (padLeft + ((idx - x0) / (x1 - x0)) * plotW);
        const iStart = Math.max(0, Math.floor(x0)), iEnd = Math.min(labels.length - 1, Math.ceil(x1));
        const stepX = Math.max(1, Math.floor(Math.max(1, iEnd - iStart + 1) / 12));
        ctx.fillStyle = "#1f2937"; ctx.font = "11px Arial, sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "top";
        for (let idx = iStart; idx <= iEnd; idx += stepX) {
          const xp = xPos(idx);
          if (xp >= padLeft - 10 && xp <= padLeft + plotW + 10) {
            ctx.beginPath(); ctx.moveTo(xp, padTop + plotH); ctx.lineTo(xp, padTop + plotH + 5); ctx.stroke();
            ctx.fillText(labels[idx], xp, padTop + plotH + 8);
          }
        }
      }

      function plotLine(ctx, arr, color, width, dash, xPos, yPos, padLeft, plotW) {
        ctx.save();
        ctx.strokeStyle = color; ctx.fillStyle = color; ctx.lineWidth = width;
        if (dash) ctx.setLineDash(dash);
        let started = false; ctx.beginPath();
        arr.forEach((v, idx) => {
          if (typeof v !== "number" || Number.isNaN(v)) { started = false; return; }
          const xp = xPos(idx), yp = yPos(v);
          if (!started) { ctx.moveTo(xp, yp); started = true; } else { ctx.lineTo(xp, yp); }
        });
        ctx.stroke();
        ctx.setLineDash([]);
        arr.forEach((v, idx) => {
          if (typeof v !== "number" || Number.isNaN(v)) return;
          const xp = xPos(idx), yp = yPos(v);
          if (xp >= padLeft - 4 && xp <= padLeft + plotW + 4) {
            ctx.beginPath(); ctx.arc(xp, yp, 3.2, 0, Math.PI * 2); ctx.fill();
          }
        });
        ctx.restore();
      }

      function drawHLimitLine(ctx, valC, color, dash, labelTxt, yPos, padLeft, plotW) {
        if (typeof valC !== "number" || Number.isNaN(valC)) return;
        const yp = yPos(valC);
        ctx.save();
        ctx.strokeStyle = color;
        ctx.fillStyle = color;
        ctx.lineWidth = 1.6;
        if (dash) ctx.setLineDash(dash);
        ctx.beginPath();
        ctx.moveTo(padLeft, yp);
        ctx.lineTo(padLeft + plotW, yp);
        ctx.stroke();
        ctx.setLineDash([]);
        ctx.font = "bold 10.5px Arial, sans-serif";
        ctx.textAlign = "right";
        ctx.textBaseline = "bottom";
        ctx.fillText(labelTxt, padLeft + plotW - 6, yp - 2);
        ctx.restore();
      }

      function renderCylChart(canvasId, legId, key, dataObj) {
        const legItems = ["c1","c2","c3","c4","c5","c6"].map(k => ({ color: CYL_COLORS[k], label: CYL_NAMES[k] }));
        if (key === "climb" || key === "cruise") {
          legItems.push({ color: "#fef08a", label: "Fascia Attenzione Alta (215–260 °C / 419–500 °F)" });
          legItems.push({ color: "#dc2626", label: "Limite Max CHT (260 °C / 500 °F)" });
        }
        setLegend(legId, legItems);
        const canvas = document.getElementById(canvasId);
        if (!canvas) return;
        const cssW = Math.max(420, Math.floor(canvas.getBoundingClientRect().width || canvas.parentElement.clientWidth || 1060));
        const cssH = 360;
        const dpr = window.devicePixelRatio || 1;
        canvas.width = Math.floor(cssW * dpr); canvas.height = Math.floor(cssH * dpr);
        const ctx = canvas.getContext("2d"); ctx.save(); ctx.scale(dpr, dpr); ctx.clearRect(0, 0, cssW, cssH);

        const st = ST[key];
        if (st.xMax === null) initState(key);
        const labels = (dataObj && dataObj.labels) || [];
        const cyls = (dataObj && dataObj.cyls) || {};
        const { padLeft, padTop, plotW, plotH } = drawFrame(ctx, cssW, cssH, st, "Temperatura (°C)", "Temperatura (°F)", false);

        if (!labels.length) {
          ctx.fillStyle = "#6b7280"; ctx.font = "13px Arial, sans-serif"; ctx.textAlign = "center";
          ctx.fillText("Nessun dato disponibile per il periodo selezionato.", padLeft + plotW / 2, padTop + plotH / 2);
          ctx.restore(); return;
        }

        const x0 = st.xMin, x1 = Math.max(st.xMin + 0.0001, st.xMax);
        const xPos = idx => (labels.length === 1) ? (padLeft + plotW / 2) : (padLeft + ((idx - x0) / (x1 - x0)) * plotW);
        const yPos = v => padTop + ((st.yMaxC - v) / Math.max(0.0001, st.yMaxC - st.yMinC)) * plotH;

        drawDateTicks(ctx, labels, st, padLeft, padTop, plotW, plotH);
        ctx.save(); ctx.beginPath(); ctx.rect(padLeft, padTop, plotW, plotH); ctx.clip();
        function drawHighAttnBand(ctx, lowC, highC, yPos, padLeft, plotW) {
          if (typeof lowC !== "number" || typeof highC !== "number") return;
          const yLow = yPos(lowC);
          const yHigh = yPos(highC);
          const topY = Math.min(yLow, yHigh);
          const hBand = Math.abs(yLow - yHigh);
          if (hBand <= 0) return;
          ctx.save();
          ctx.fillStyle = "rgba(254, 249, 195, 0.58)";
          ctx.fillRect(padLeft, topY, plotW, hBand);
          ctx.restore();
        }

        if (key === "climb") {
          drawHighAttnBand(ctx, 215.0, 260.0, yPos, padLeft, plotW);
          drawHLimitLine(ctx, 215.0, "#d97706", [5, 4], "Attenzione Alta 215 °C (419 °F)", yPos, padLeft, plotW);
          drawHLimitLine(ctx, 260.0, "#dc2626", [8, 4], "Limite CHT 260 °C (500 °F)", yPos, padLeft, plotW);
        } else if (key === "cruise") {
          drawHighAttnBand(ctx, 215.0, 260.0, yPos, padLeft, plotW);
          drawHLimitLine(ctx, 215.0, "#d97706", [5, 4], "Attenzione Alta 215 °C (419 °F)", yPos, padLeft, plotW);
          drawHLimitLine(ctx, 260.0, "#dc2626", [8, 4], "Limite CHT 260 °C (500 °F)", yPos, padLeft, plotW);
        }
        ["c1","c2","c3","c4","c5","c6"].forEach(k => plotLine(ctx, cyls[k] || [], CYL_COLORS[k], 2, null, xPos, yPos, padLeft, plotW));
        ctx.restore(); ctx.restore();
      }

      function renderDeltaShockChart() {
        setLegend("cht_leg_ds", [
          { color: "#1d4ed8", label: "Max Aumento CHT Salite (+°C/min / +°F/min)" },
          { color: "#7c3aed", label: "Max Raffreddamento CHT Discese (-°C/min / -°F/min)" },
          { color: "#fef08a", label: "Fascia Attenzione (±20.0 → ±27.8 °C/min)" },
          { color: "#dc2626", label: "Limite Shock CHT (±27.8 °C/min / ±50.0 °F/min)" }
        ]);
        const canvas = document.getElementById("cht_can_ds");
        if (!canvas) return;
        const cssW = Math.max(420, Math.floor(canvas.getBoundingClientRect().width || canvas.parentElement.clientWidth || 1060));
        const cssH = 360;
        const dpr = window.devicePixelRatio || 1;
        canvas.width = Math.floor(cssW * dpr); canvas.height = Math.floor(cssH * dpr);
        const ctx = canvas.getContext("2d"); ctx.save(); ctx.scale(dpr, dpr); ctx.clearRect(0, 0, cssW, cssH);

        const st = ST.ds;
        if (st.xMax === null) initState("ds");
        const d = DIAG.delta_shock_chart || { labels: [], rise_c_min: [], drop_c_min: [] };
        const labels = d.labels || [];
        const riseArr = d.rise_c_min || [];
        const dropArr = d.drop_c_min || [];
        const { padLeft, padTop, plotW, plotH } = drawFrame(ctx, cssW, cssH, st, "Rateo Variazione CHT (°C/min)", "Rateo Variazione CHT (°F/min)", true);

        if (!labels.length) {
          ctx.fillStyle = "#6b7280"; ctx.font = "13px Arial, sans-serif"; ctx.textAlign = "center";
          ctx.fillText("Nessun dato di variazione CHT in salita o discesa disponibile nel periodo selezionato.", padLeft + plotW / 2, padTop + plotH / 2);
          ctx.restore(); return;
        }

        const x0 = st.xMin, x1 = Math.max(st.xMin + 0.0001, st.xMax);
        const xPos = idx => (labels.length === 1) ? (padLeft + plotW / 2) : (padLeft + ((idx - x0) / (x1 - x0)) * plotW);
        const yPos = v => padTop + ((st.yMaxC - v) / Math.max(0.0001, st.yMaxC - st.yMinC)) * plotH;

        drawDateTicks(ctx, labels, st, padLeft, padTop, plotW, plotH);
        ctx.save(); ctx.beginPath(); ctx.rect(padLeft, padTop, plotW, plotH); ctx.clip();

        function drawYellowBandDs(v1, v2) {
          const y1 = yPos(v1), y2 = yPos(v2);
          const topY = Math.min(y1, y2);
          const hB = Math.abs(y1 - y2);
          if (hB > 0) {
            ctx.save();
            ctx.fillStyle = "rgba(254, 249, 195, 0.62)";
            ctx.fillRect(padLeft, topY, plotW, hB);
            ctx.restore();
          }
        }

        // Light yellow attention bands: +20..+27.8 °C/min (increase) and -20..-27.8 °C/min (cooling/decrease)
        drawYellowBandDs(20.0, 27.8);
        drawYellowBandDs(-20.0, -27.8);

        // Zero reference axis
        drawHLimitLine(ctx, 0.0, "#6b7280", [2, 2], "0 °C/min", yPos, padLeft, plotW);

        // Yellow band inner thresholds (±20 °C/min)
        drawHLimitLine(ctx, 20.0, "#d97706", [4, 4], "Attenzione Aumento +20.0 °C/min (+36 °F/min)", yPos, padLeft, plotW);
        drawHLimitLine(ctx, -20.0, "#d97706", [4, 4], "Attenzione Raffreddamento -20.0 °C/min (-36 °F/min)", yPos, padLeft, plotW);

        // Red limit lines at +27.8 °C/min and -27.8 °C/min (50 °F/min)
        drawHLimitLine(ctx, 27.8, "#dc2626", [8, 4], "Limite Aumento +27.8 °C/min (+50 °F/min)", yPos, padLeft, plotW);
        drawHLimitLine(ctx, -27.8, "#dc2626", [8, 4], "Limite Raffreddamento -27.8 °C/min (-50 °F/min)", yPos, padLeft, plotW);

        plotLine(ctx, riseArr, "#1d4ed8", 2.3, null, xPos, yPos, padLeft, plotW);
        plotLine(ctx, dropArr, "#7c3aed", 2.3, null, xPos, yPos, padLeft, plotW);
        ctx.restore(); ctx.restore();
      }

      function getFilteredTrendData() {
        const raw = DIAG.trend_chart || { labels: [], norm_c: [], base_c: [] };
        const rawLabels = raw.labels || [];
        const rawNorm = raw.norm_c || [];
        const rawBase = raw.base_c || [];
        const cb = document.getElementById("trend_spike_filter_cb");
        const thInp = document.getElementById("trend_spike_thresh_inp");
        const badgeEl = document.getElementById("trend_filter_badge");
        const active = cb ? cb.checked : false;
        const thresh = Math.max(1, Number(thInp ? thInp.value : 20) || 20);
        const refBase = (DIAG.baseline_c !== null && DIAG.baseline_c !== undefined) ? Number(DIAG.baseline_c) : null;

        if (!active || refBase === null || Number.isNaN(refBase)) {
          if (badgeEl) badgeEl.textContent = "";
          return {
            labels: rawLabels,
            norm_c: rawNorm,
            base_c: rawBase,
            baseline_c: refBase,
            thresh: thresh,
            active: false,
            removedCount: 0
          };
        }

        const fLabels = [];
        const fNorm = [];
        let removed = 0;
        for (let i = 0; i < rawLabels.length; i++) {
          const val = rawNorm[i];
          if (typeof val === "number" && !Number.isNaN(val)) {
            if (Math.abs(val - refBase) > thresh) {
              removed++;
              continue;
            }
          }
          fLabels.push(rawLabels[i]);
          fNorm.push(val);
        }

        const validFiltered = fNorm.filter(v => typeof v === "number" && !Number.isNaN(v));
        const newBase = validFiltered.length
          ? Number((validFiltered.reduce((a, b) => a + b, 0) / validFiltered.length).toFixed(1))
          : refBase;
        const fBase = fLabels.map(() => newBase);

        if (badgeEl) {
          badgeEl.textContent = removed > 0
            ? `(${removed} picchi esclusi oltre ±${thresh} °C)`
            : `(0 picchi oltre ±${thresh} °C)`;
        }

        return {
          labels: fLabels,
          norm_c: fNorm,
          base_c: fBase,
          baseline_c: newBase,
          thresh: thresh,
          active: true,
          removedCount: removed
        };
      }

      window.onTrendFilterChange = function() {
        ST.trend.hoverPt = null;
        initState("trend");
        renderTrendChart();
      };

      function renderTrendChart() {
        const d = getFilteredTrendData();
        const bVal = (d.baseline_c !== null && d.baseline_c !== undefined) ? Number(d.baseline_c) : null;
        const baseLbl = (bVal !== null && !Number.isNaN(bVal))
          ? `Baseline Normalizzata (${bVal.toFixed(1)} °C)`
          : "Baseline Normalizzata";
        const bandLbl = d.active
          ? `Soglia Filtro Picchi (±${d.thresh} °C)`
          : `Banda Tolleranza Baseline (±${d.thresh} °C)`;
        setLegend("cht_leg_trend", [
          { color: "#059669", label: "CHT Normalizzata (OAT / Potenza)" },
          { color: "#111827", label: baseLbl },
          { color: "#db2777", label: bandLbl }
        ]);
        const canvas = document.getElementById("cht_can_trend");
        if (!canvas) return;
        const cssW = Math.max(420, Math.floor(canvas.getBoundingClientRect().width || canvas.parentElement.clientWidth || 1060));
        const cssH = 360;
        const dpr = window.devicePixelRatio || 1;
        canvas.width = Math.floor(cssW * dpr); canvas.height = Math.floor(cssH * dpr);
        const ctx = canvas.getContext("2d"); ctx.save(); ctx.scale(dpr, dpr); ctx.clearRect(0, 0, cssW, cssH);

        const st = ST.trend;
        if (st.xMax === null) initState("trend");
        const labels = d.labels || [];
        const { padLeft, padTop, plotW, plotH } = drawFrame(ctx, cssW, cssH, st, "Temperatura Normalizzata (°C)", "Temperatura Normalizzata (°F)", false);

        if (!labels.length) {
          ctx.fillStyle = "#6b7280"; ctx.font = "13px Arial, sans-serif"; ctx.textAlign = "center";
          ctx.fillText("Nessun dato di trend normalizzato disponibile nel periodo selezionato.", padLeft + plotW / 2, padTop + plotH / 2);
          ctx.restore(); return;
        }

        const x0 = st.xMin, x1 = Math.max(st.xMin + 0.0001, st.xMax);
        const xPos = idx => (labels.length === 1) ? (padLeft + plotW / 2) : (padLeft + ((idx - x0) / (x1 - x0)) * plotW);
        const yPos = v => padTop + ((st.yMaxC - v) / Math.max(0.0001, st.yMaxC - st.yMinC)) * plotH;

        drawDateTicks(ctx, labels, st, padLeft, padTop, plotW, plotH);
        ctx.save(); ctx.beginPath(); ctx.rect(padLeft, padTop, plotW, plotH); ctx.clip();
        if (typeof bVal === "number" && !Number.isNaN(bVal)) {
          const th = d.thresh || 20;
          drawHLimitLine(ctx, bVal + th, "#db2777", [4, 4], `Soglia +${th} °C (${(bVal + th).toFixed(1)} °C)`, yPos, padLeft, plotW);
          drawHLimitLine(ctx, bVal - th, "#db2777", [4, 4], `Soglia -${th} °C (${(bVal - th).toFixed(1)} °C)`, yPos, padLeft, plotW);
        }
        plotLine(ctx, d.norm_c || [], "#059669", 2.4, null, xPos, yPos, padLeft, plotW);
        plotLine(ctx, d.base_c || [], "#111827", 2.0, [7, 4], xPos, yPos, padLeft, plotW);
        ctx.restore(); ctx.restore();
      }

      function redrawAllDiag() {
        renderCylChart("cht_can_climb", "cht_leg_climb", "climb", DIAG.climb_chart);
        renderCylChart("cht_can_cruise", "cht_leg_cruise", "cruise", DIAG.cruise_chart);
        renderDeltaShockChart();
        renderTrendChart();
      }

      function getSeriesLen(key) {
        if (key === "climb") return ((DIAG.climb_chart && DIAG.climb_chart.labels) || []).length;
        if (key === "cruise") return ((DIAG.cruise_chart && DIAG.cruise_chart.labels) || []).length;
        if (key === "ds") return ((DIAG.delta_shock_chart && DIAG.delta_shock_chart.labels) || []).length;
        return (getFilteredTrendData().labels || []).length;
      }

      window.zoomDiag = function(key, factor) {
        const st = ST[key];
        if (st.xMax === null) initState(key);
        const maxIdx = Math.max(0, getSeriesLen(key) - 1);
        const spanX = Math.max(1, st.xMax - st.xMin);
        const newSpanX = Math.min(Math.max(1, maxIdx), Math.max(1, spanX * factor));
        const midX = (st.xMin + st.xMax) / 2;
        st.xMin = Math.max(0, midX - newSpanX / 2);
        st.xMax = Math.min(maxIdx, st.xMin + newSpanX);
        if (st.xMax - st.xMin < newSpanX) st.xMin = Math.max(0, st.xMax - newSpanX);

        const spanY = Math.max(4, st.yMaxC - st.yMinC);
        const newSpanY = Math.max(4, spanY * factor);
        const midY = (st.yMinC + st.yMaxC) / 2;
        st.yMinC = midY - newSpanY / 2;
        st.yMaxC = midY + newSpanY / 2;
        redrawAllDiag();
      };

      window.resetDiag = function(key) {
        initState(key);
        redrawAllDiag();
      };

      function collectHoverPoints(key, cssW, cssH, st) {
        const padLeft = 72, padRight = 76, padTop = 22, padBottom = 56;
        const plotW = Math.max(120, cssW - padLeft - padRight);
        const plotH = Math.max(120, cssH - padTop - padBottom);
        const pts = [];

        if (key === "climb" || key === "cruise") {
          const dObj = (key === "climb" ? DIAG.climb_chart : DIAG.cruise_chart) || { labels: [], cyls: {} };
          const labels = dObj.labels || [];
          const cyls = dObj.cyls || {};
          if (!labels.length) return pts;
          const x0 = st.xMin, x1 = Math.max(st.xMin + 0.0001, st.xMax);
          const xPos = idx => (labels.length === 1) ? (padLeft + plotW / 2) : (padLeft + ((idx - x0) / (x1 - x0)) * plotW);
          const yPos = v => padTop + ((st.yMaxC - v) / Math.max(0.0001, st.yMaxC - st.yMinC)) * plotH;
          ["c1","c2","c3","c4","c5","c6"].forEach(k => {
            (cyls[k] || []).forEach((v, idx) => {
              if (typeof v !== "number" || Number.isNaN(v)) return;
              const px = xPos(idx), py = yPos(v);
              const valF = (v * 9) / 5 + 32;
              pts.push({
                x: px, y: py,
                dateLbl: labels[idx] || "-",
                seriesLbl: CYL_NAMES[k],
                color: CYL_COLORS[k],
                text: `${labels[idx] || "-"} | ${CYL_NAMES[k]}: ${v.toFixed(1)} °C (${valF.toFixed(1)} °F)`
              });
            });
          });
        } else if (key === "ds") {
          const dObj = DIAG.delta_shock_chart || { labels: [], rise_c_min: [], drop_c_min: [] };
          const labels = dObj.labels || [];
          if (!labels.length) return pts;
          const x0 = st.xMin, x1 = Math.max(st.xMin + 0.0001, st.xMax);
          const xPos = idx => (labels.length === 1) ? (padLeft + plotW / 2) : (padLeft + ((idx - x0) / (x1 - x0)) * plotW);
          const yPos = v => padTop + ((st.yMaxC - v) / Math.max(0.0001, st.yMaxC - st.yMinC)) * plotH;
          (dObj.rise_c_min || []).forEach((v, idx) => {
            if (typeof v !== "number" || Number.isNaN(v)) return;
            const px = xPos(idx), py = yPos(v);
            const valF = (v * 9) / 5;
            pts.push({
              x: px, y: py,
              dateLbl: labels[idx] || "-",
              seriesLbl: "Max Aumento Salite",
              color: "#1d4ed8",
              text: `${labels[idx] || "-"} | Max Aumento Salita: +${Math.abs(v).toFixed(1)} °C/min (+${Math.abs(valF).toFixed(1)} °F/min)`
            });
          });
          (dObj.drop_c_min || []).forEach((v, idx) => {
            if (typeof v !== "number" || Number.isNaN(v)) return;
            const px = xPos(idx), py = yPos(v);
            const valF = (v * 9) / 5;
            pts.push({
              x: px, y: py,
              dateLbl: labels[idx] || "-",
              seriesLbl: "Max Raffreddamento Discese",
              color: "#7c3aed",
              text: `${labels[idx] || "-"} | Max Raffreddamento Discesa: -${Math.abs(v).toFixed(1)} °C/min (-${Math.abs(valF).toFixed(1)} °F/min)`
            });
          });
        } else if (key === "trend") {
          const dObj = getFilteredTrendData();
          const labels = dObj.labels || [];
          if (!labels.length) return pts;
          const x0 = st.xMin, x1 = Math.max(st.xMin + 0.0001, st.xMax);
          const xPos = idx => (labels.length === 1) ? (padLeft + plotW / 2) : (padLeft + ((idx - x0) / (x1 - x0)) * plotW);
          const yPos = v => padTop + ((st.yMaxC - v) / Math.max(0.0001, st.yMaxC - st.yMinC)) * plotH;
          (dObj.norm_c || []).forEach((v, idx) => {
            if (typeof v !== "number" || Number.isNaN(v)) return;
            const px = xPos(idx), py = yPos(v);
            const valF = (v * 9) / 5 + 32;
            pts.push({
              x: px, y: py,
              dateLbl: labels[idx] || "-",
              seriesLbl: "CHT Normalizzata",
              color: "#059669",
              text: `${labels[idx] || "-"} | CHT Norm.: ${v.toFixed(1)} °C (${valF.toFixed(1)} °F)`
            });
          });
        }
        return pts;
      }

      function drawHoverTooltip(canvasId, key) {
        const st = ST[key];
        if (!st || !st.hoverPt) return;
        const canvas = document.getElementById(canvasId);
        if (!canvas) return;
        const cssW = Math.max(420, Math.floor(canvas.getBoundingClientRect().width || canvas.parentElement.clientWidth || 1060));
        const cssH = 360;
        const dpr = window.devicePixelRatio || 1;
        const ctx = canvas.getContext("2d");
        ctx.save();
        ctx.scale(dpr, dpr);

        const hp = st.hoverPt;
        // Highlight hovered point
        ctx.beginPath();
        ctx.arc(hp.x, hp.y, 6, 0, Math.PI * 2);
        ctx.strokeStyle = "#111827";
        ctx.lineWidth = 2;
        ctx.stroke();

        ctx.font = "bold 12px Arial, sans-serif";
        const padBoxX = 10;
        const boxW = Math.min(cssW - 20, Math.max(150, ctx.measureText(hp.text).width + padBoxX * 2));
        const boxH = 28;
        let bx = hp.x + 12;
        if (bx + boxW > cssW - 10) bx = Math.max(10, hp.x - boxW - 12);
        let by = hp.y - boxH - 10;
        if (by < 8) by = Math.min(cssH - boxH - 8, hp.y + 12);

        ctx.fillStyle = "rgba(17, 24, 39, 0.94)";
        ctx.fillRect(bx, by, boxW, boxH);
        ctx.strokeStyle = hp.color || "#ffffff";
        ctx.lineWidth = 1.5;
        ctx.strokeRect(bx, by, boxW, boxH);

        ctx.fillStyle = "#ffffff";
        ctx.textAlign = "left";
        ctx.textBaseline = "middle";
        ctx.fillText(hp.text, bx + padBoxX, by + boxH / 2);

        ctx.restore();
      }

      function bindDiag(canvasId, key) {
        const canvas = document.getElementById(canvasId);
        if (!canvas) return;
        canvas.addEventListener("wheel", function(e) {
          e.preventDefault();
          window.zoomDiag(key, e.deltaY < 0 ? 0.8 : 1.25);
        }, { passive: false });
        canvas.addEventListener("dblclick", function() { window.resetDiag(key); });
        canvas.addEventListener("mousedown", function(e) {
          const st = ST[key]; st.drag = true; st.lx = e.clientX; st.ly = e.clientY;
          canvas.style.cursor = "grabbing";
        });
        canvas.addEventListener("mousemove", function(e) {
          const st = ST[key];
          if (!st) return;
          const rect = canvas.getBoundingClientRect();
          const mx = e.clientX - rect.left;
          const my = e.clientY - rect.top;
          const cssW = Math.max(420, Math.floor(rect.width || canvas.parentElement.clientWidth || 1060));
          const cssH = 360;
          const cands = collectHoverPoints(key, cssW, cssH, st);
          let best = null;
          let bestDist = 18;
          cands.forEach(pt => {
            const dist = Math.hypot(pt.x - mx, pt.y - my);
            if (dist <= bestDist) {
              bestDist = dist;
              best = pt;
            }
          });
          st.hoverPt = best;
          redrawAllDiag();
          if (best) drawHoverTooltip(canvasId, key);
        });
        canvas.addEventListener("mouseleave", function() {
          const st = ST[key];
          if (st && st.hoverPt) {
            st.hoverPt = null;
            redrawAllDiag();
          }
        });
        window.addEventListener("mousemove", function(e) {
          const st = ST[key]; if (!st || !st.drag) return;
          const maxIdx = Math.max(0, getSeriesLen(key) - 1);
          const dx = e.clientX - st.lx, dy = e.clientY - st.ly;
          st.lx = e.clientX; st.ly = e.clientY;
          const spanX = Math.max(1, (st.xMax !== null ? st.xMax : maxIdx) - st.xMin);
          const shiftX = -(dx / 750) * spanX;
          let nx0 = st.xMin + shiftX, nx1 = (st.xMax !== null ? st.xMax : maxIdx) + shiftX;
          if (nx0 < 0) { nx1 -= nx0; nx0 = 0; }
          if (nx1 > maxIdx) { nx0 -= (nx1 - maxIdx); nx1 = maxIdx; }
          st.xMin = Math.max(0, nx0); st.xMax = Math.min(maxIdx, nx1);

          const spanY = Math.max(4, st.yMaxC - st.yMinC);
          const shiftY = (dy / 280) * spanY;
          st.yMinC += shiftY; st.yMaxC += shiftY;
          redrawAllDiag();
        });
        window.addEventListener("mouseup", function() {
          const st = ST[key]; if (st && st.drag) { st.drag = false; canvas.style.cursor = "grab"; }
        });
      }

      window.addEventListener("DOMContentLoaded", function() {
        ["climb", "cruise", "ds", "trend"].forEach(k => initState(k));
        redrawAllDiag();
        bindDiag("cht_can_climb", "climb");
        bindDiag("cht_can_cruise", "cruise");
        bindDiag("cht_can_ds", "ds");
        bindDiag("cht_can_trend", "trend");
      });
      window.addEventListener("resize", redrawAllDiag);
    })();
  </script>

  {% elif tab == 'pm_egt' %}
  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">Analisi Elemento: EGT (Exhaust Gas Temperature)</h2>
      <span class="badge OK">Ultimo aggiornamento voli: {{ pm_data.last_flight_dt }}</span>
    </div>
    <div class="sub">Andamento picchi EGT correlato a Fuel Flow, regime, quota e temperatura esterna.</div>
    <div class="scroll" style="max-height:540px;">
      <table>
        <thead>
          <tr><th>Data/Ora</th><th>File</th><th>Fase di Volo</th><th>Quota (ft)</th><th>OAT (°C)</th><th>FF (GPH)</th><th>EGT Max (°C)</th><th>Valutazione</th></tr>
        </thead>
        <tbody>
          {% for row in pm_data.telemetry %}
          {% set lvl = row.alert_level or 'OK' %}
          <tr>
            <td style="white-space:nowrap;">{{ row.recorded_at }}</td>
            <td>{{ row.source_file or '-' }}</td>
            <td>{{ row.flight_phase or '-' }}</td>
            <td>{{ row.altitude_ft if row.altitude_ft is not none else '-' }}</td>
            <td>{{ row.oat_c if row.oat_c is not none else '-' }}</td>
            <td>{{ row.ff_gph if row.ff_gph is not none else '-' }}</td>
            <td><strong>{{ row.egt_max_c if row.egt_max_c is not none else '-' }}</strong></td>
            <td><span class="badge {{ 'OK' if lvl == 'OK' else ('SCADUTA' if 'L1' in lvl else 'IN_SCADENZA') }}">{{ lvl }}</span></td>
          </tr>
          {% else %}
          <tr><td colspan="8">Nessun dato EGT disponibile.</td></tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  {% elif tab == 'pm_power' %}
  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">Analisi Elemento: Potenza &amp; Alimentazione (RPM / MAP / Fuel Flow)</h2>
      <span class="badge OK">Ultimo aggiornamento voli: {{ pm_data.last_flight_dt }}</span>
    </div>
    <div class="sub">Confronto ripetibile di regime (RPM), pressione collettore (MAP) e flusso carburante (FF) rispetto a quota e OAT.</div>
    <div class="scroll" style="max-height:540px;">
      <table>
        <thead>
          <tr><th>Data/Ora</th><th>File</th><th>Fase</th><th>Quota (ft)</th><th>OAT (°C)</th><th>RPM</th><th>MAP (inHg)</th><th>FF (GPH)</th></tr>
        </thead>
        <tbody>
          {% for row in pm_data.telemetry %}
          <tr>
            <td style="white-space:nowrap;">{{ row.recorded_at }}</td>
            <td>{{ row.source_file or '-' }}</td>
            <td>{{ row.flight_phase or '-' }}</td>
            <td>{{ row.altitude_ft if row.altitude_ft is not none else '-' }}</td>
            <td>{{ row.oat_c if row.oat_c is not none else '-' }}</td>
            <td><strong>{{ row.rpm if row.rpm is not none else '-' }}</strong></td>
            <td><strong>{{ row.map_inhg if row.map_inhg is not none else '-' }}</strong></td>
            <td><strong>{{ row.ff_gph if row.ff_gph is not none else '-' }}</strong></td>
          </tr>
          {% else %}
          <tr><td colspan="8">Nessun dato RPM / MAP / FF disponibile.</td></tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  {% elif tab == 'pm_oil_sys' %}
  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">Analisi Elemento: Pressione &amp; Temperatura Olio (OP / OT)</h2>
      <span class="badge OK">Ultimo aggiornamento voli: {{ pm_data.last_flight_dt }}</span>
    </div>
    <div class="sub">Monitoraggio in volo della pressione olio (OP in PSI) e temperatura olio (OT in °C) rispetto a OAT e fase di volo.</div>
    <div class="scroll" style="max-height:540px;">
      <table>
        <thead>
          <tr><th>Data/Ora</th><th>File</th><th>Fase</th><th>Quota (ft)</th><th>OAT (°C)</th><th>Pressione Olio OP (PSI)</th><th>Temperatura Olio OT (°C)</th><th>Valutazione</th></tr>
        </thead>
        <tbody>
          {% for row in pm_data.telemetry %}
          {% set lvl = row.alert_level or 'OK' %}
          <tr>
            <td style="white-space:nowrap;">{{ row.recorded_at }}</td>
            <td>{{ row.source_file or '-' }}</td>
            <td>{{ row.flight_phase or '-' }}</td>
            <td>{{ row.altitude_ft if row.altitude_ft is not none else '-' }}</td>
            <td>{{ row.oat_c if row.oat_c is not none else '-' }}</td>
            <td><strong>{{ row.op_psi if row.op_psi is not none else '-' }}</strong></td>
            <td><strong>{{ row.ot_c if row.ot_c is not none else '-' }}</strong></td>
            <td><span class="badge {{ 'OK' if lvl == 'OK' else ('SCADUTA' if 'L1' in lvl else 'IN_SCADENZA') }}">{{ lvl }}</span></td>
          </tr>
          {% else %}
          <tr><td colspan="8">Nessun dato OP / OT disponibile.</td></tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  {% elif tab == 'pm_elec' %}
  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">Analisi Elemento: Impianto Elettrico (Tensione Bus &amp; Corrente)</h2>
      <span class="badge OK">Ultimo aggiornamento voli: {{ pm_data.last_flight_dt }}</span>
    </div>
    <div class="sub">Monitoraggio tensione bus (V) e corrente alternatore/batteria (A) nei log di volo.</div>
    <div class="scroll" style="max-height:540px;">
      <table>
        <thead>
          <tr><th>Data/Ora</th><th>File</th><th>Fase</th><th>RPM</th><th>Tensione Bus (V)</th><th>Corrente (A)</th><th>Valutazione</th></tr>
        </thead>
        <tbody>
          {% for row in pm_data.telemetry %}
          {% set lvl = row.alert_level or 'OK' %}
          <tr>
            <td style="white-space:nowrap;">{{ row.recorded_at }}</td>
            <td>{{ row.source_file or '-' }}</td>
            <td>{{ row.flight_phase or '-' }}</td>
            <td>{{ row.rpm if row.rpm is not none else '-' }}</td>
            <td><strong>{{ row.bus_v if row.bus_v is not none else '-' }}</strong></td>
            <td><strong>{{ row.current_a if row.current_a is not none else '-' }}</strong></td>
            <td><span class="badge {{ 'OK' if lvl == 'OK' else ('SCADUTA' if 'L1' in lvl else 'IN_SCADENZA') }}">{{ lvl }}</span></td>
          </tr>
          {% else %}
          <tr><td colspan="7">Nessun dato elettrico disponibile.</td></tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  {% elif tab == 'pm_oil_lab' %}
  <style>
    .oil-chem-col { min-width: 78px; width: 78px; text-align: right; }
    .oil-note-col { max-width: 165px; width: 165px; white-space: normal !important; word-break: break-word; line-height: 1.3; font-size: 12px; }
  </style>
  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">Analisi Elemento: Spettrometria &amp; Chimico-Fisica Olio</h2>
      <span class="badge OK">Ultima analisi olio: {{ pm_data.last_oil_dt }}</span>
    </div>
    <div class="sub">Trend nel tempo di viscosità, indice di viscosità, densità, metalli d'usura (Fe, Cu, Pb, Al, Cr, Si) e additivi (P, Ca, Zn, Mg).</div>
    <div class="scroll" style="max-height:540px;">
      <table>
        <thead>
          <tr>
            <th>N° Analisi</th><th>Data</th><th>Lubrificante</th><th>Visc. 100°C</th><th>Visc. 40°C</th><th>IV</th><th>Densità</th>
            <th class="oil-chem-col">Fe</th><th class="oil-chem-col">Cu</th><th class="oil-chem-col">Pb</th>
            <th class="oil-chem-col">Al</th><th class="oil-chem-col">Cr</th><th class="oil-chem-col">Si</th>
            <th class="oil-chem-col">P</th><th class="oil-chem-col">Ca</th><th class="oil-chem-col">Zn</th><th class="oil-chem-col">Mg</th>
            <th class="oil-note-col">Note</th><th>Doc</th>
          </tr>
        </thead>
        <tbody>
          {% for a in pm_data.oil_analyses %}
          <tr>
            <td><strong>{{ a.analysis_no or '-' }}</strong></td>
            <td style="white-space:nowrap;">{{ fmt_dmy(a.sample_date) }}</td>
            <td>{{ a.lubricant or '-' }}</td>
            <td>{{ a.visc_100c if a.visc_100c is not none else '-' }}</td>
            <td>{{ a.visc_40c if a.visc_40c is not none else '-' }}</td>
            <td>{{ a.visc_index if a.visc_index is not none else '-' }}</td>
            <td>{{ a.density_15c if a.density_15c is not none else '-' }}</td>
            <td class="oil-chem-col"><strong>{{ a.fe_ppm if a.fe_ppm is not none else '-' }}</strong></td>
            <td class="oil-chem-col"><strong>{{ a.cu_ppm if a.cu_ppm is not none else '-' }}</strong></td>
            <td class="oil-chem-col"><strong>{{ a.pb_ppm if a.pb_ppm is not none else '-' }}</strong></td>
            <td class="oil-chem-col">{{ a.al_ppm if a.al_ppm is not none else '-' }}</td>
            <td class="oil-chem-col">{{ a.cr_ppm if a.cr_ppm is not none else '-' }}</td>
            <td class="oil-chem-col">{{ a.si_ppm if a.si_ppm is not none else '-' }}</td>
            <td class="oil-chem-col">{{ a.p_ppm if a.p_ppm is not none else '-' }}</td>
            <td class="oil-chem-col">{{ a.ca_ppm if a.ca_ppm is not none else '-' }}</td>
            <td class="oil-chem-col">{{ a.zn_ppm if a.zn_ppm is not none else '-' }}</td>
            <td class="oil-chem-col">{{ a.mg_ppm if a.mg_ppm is not none else '-' }}</td>
            <td class="oil-note-col">{{ a.lab_notes or '-' }}</td>
            <td>{% if a.doc_rel_path %}<a href="{{ url_for('serve_doc', rel_path=a.doc_rel_path) }}" target="_blank">File</a>{% else %}-{% endif %}</td>
          </tr>
          {% else %}
          <tr><td colspan="19">Nessuna analisi olio disponibile.</td></tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  <div class="section">
    <h2 style="margin-top:0;">Grafici Elementi Chimici Analizzati — Un Grafico Ogni 5 Dati (di 10)</h2>
    <div class="sub">Asse X: Data analisi | Asse Y: Valori (ppm) — Suddiviso in blocchi da 5 dati (primi 10 record cronologici).</div>
    <div id="oil_chem_charts_container" class="two-col"></div>
  </div>

  <script>
    (function() {
      const OIL_ROWS = {{ pm_data.oil_analyses|tojson }};
      const CHEM_FIELDS = [
        { key: "fe_ppm", label: "Fe (ppm)", color: "#1d4ed8" },
        { key: "cu_ppm", label: "Cu (ppm)", color: "#dc2626" },
        { key: "pb_ppm", label: "Pb (ppm)", color: "#059669" },
        { key: "al_ppm", label: "Al (ppm)", color: "#d97706" },
        { key: "cr_ppm", label: "Cr (ppm)", color: "#7c3aed" },
        { key: "si_ppm", label: "Si (ppm)", color: "#0891b2" },
        { key: "p_ppm",  label: "P (ppm)",  color: "#db2777" },
        { key: "ca_ppm", label: "Ca (ppm)", color: "#4f46e5" },
        { key: "zn_ppm", label: "Zn (ppm)", color: "#0d9488" },
        { key: "mg_ppm", label: "Mg (ppm)", color: "#9333ea" }
      ];

      function fmtDateIt(s) {
        if (!s) return "-";
        const m = String(s).slice(0, 10).match(/^(\d{4})-(\d{2})-(\d{2})$/);
        return m ? `${m[3]}-${m[2]}-${m[1]}` : String(s);
      }

      function drawSingleOilChart(canvas, dates, vals, titleTxt, colorHex) {
        const cssW = Math.max(320, Math.floor(canvas.getBoundingClientRect().width || canvas.parentElement.clientWidth || 480));
        const cssH = 230;
        const dpr = window.devicePixelRatio || 1;
        canvas.width = Math.floor(cssW * dpr);
        canvas.height = Math.floor(cssH * dpr);
        const ctx = canvas.getContext("2d");
        ctx.save();
        ctx.scale(dpr, dpr);
        ctx.clearRect(0, 0, cssW, cssH);

        const padL = 56, padR = 20, padT = 28, padB = 42;
        const pW = Math.max(100, cssW - padL - padR);
        const pH = Math.max(90, cssH - padT - padB);

        ctx.fillStyle = "#fcfcfd";
        ctx.fillRect(padL, padT, pW, pH);
        ctx.strokeStyle = "#374151";
        ctx.lineWidth = 1.1;
        ctx.beginPath();
        ctx.moveTo(padL, padT);
        ctx.lineTo(padL, padT + pH);
        ctx.lineTo(padL + pW, padT + pH);
        ctx.stroke();

        ctx.fillStyle = "#111827";
        ctx.font = "bold 12px Arial, sans-serif";
        ctx.textAlign = "left";
        ctx.fillText(titleTxt, padL, 16);

        const nums = vals.filter(v => typeof v === "number" && !Number.isNaN(v));
        if (!dates.length || !nums.length) {
          ctx.fillStyle = "#6b7280";
          ctx.font = "12px Arial, sans-serif";
          ctx.textAlign = "center";
          ctx.fillText("Nessun dato", padL + pW / 2, padT + pH / 2);
          ctx.restore();
          return;
        }

        const minV = Math.min(0, Math.min(...nums));
        const maxV = Math.max(...nums) * 1.12 || 10;
        const spanV = Math.max(0.0001, maxV - minV);

        ctx.font = "10.5px Arial, sans-serif";
        for (let t = 0; t <= 4; t++) {
          const frac = t / 4;
          const yVal = maxV - frac * spanV;
          const yPx = padT + frac * pH;
          ctx.strokeStyle = "#e5e7eb";
          ctx.beginPath();
          ctx.moveTo(padL, yPx);
          ctx.lineTo(padL + pW, yPx);
          ctx.stroke();
          ctx.fillStyle = "#374151";
          ctx.textAlign = "right";
          ctx.textBaseline = "middle";
          ctx.fillText(yVal.toFixed(0), padL - 6, yPx);
        }

        const n = dates.length;
        const xAt = i => (n === 1) ? (padL + pW / 2) : (padL + (i / (n - 1)) * pW);
        const yAt = v => padT + ((maxV - v) / spanV) * pH;

        ctx.strokeStyle = colorHex;
        ctx.fillStyle = colorHex;
        ctx.lineWidth = 2.2;
        ctx.beginPath();
        let started = false;
        vals.forEach((v, i) => {
          if (typeof v !== "number" || Number.isNaN(v)) { started = false; return; }
          const x = xAt(i), y = yAt(v);
          if (!started) { ctx.moveTo(x, y); started = true; } else { ctx.lineTo(x, y); }
        });
        ctx.stroke();

        vals.forEach((v, i) => {
          const x = xAt(i);
          ctx.fillStyle = "#1f2937";
          ctx.font = "10px Arial, sans-serif";
          ctx.textAlign = "center";
          ctx.textBaseline = "top";
          ctx.fillText(dates[i], x, padT + pH + 6);

          if (typeof v === "number" && !Number.isNaN(v)) {
            const y = yAt(v);
            ctx.fillStyle = colorHex;
            ctx.beginPath();
            ctx.arc(x, y, 3.5, 0, Math.PI * 2);
            ctx.fill();
            ctx.font = "bold 10px Arial, sans-serif";
            ctx.textBaseline = "bottom";
            ctx.fillText(String(v), x, y - 5);
          }
        });

        ctx.restore();
      }

      function renderAllOilCharts() {
        const container = document.getElementById("oil_chem_charts_container");
        if (!container) return;
        container.innerHTML = "";

        const chron = [...(OIL_ROWS || [])].reverse().slice(0, 10);
        const chunks = [chron.slice(0, 5), chron.slice(5, 10)];

        CHEM_FIELDS.forEach(cf => {
          chunks.forEach((chunk, cIdx) => {
            if (!chunk.length) return;
            const box = document.createElement("div");
            box.className = "box";
            const cnv = document.createElement("canvas");
            cnv.style.cssText = "width:100%;height:230px;display:block;background:#fff;border:1px solid #e5e7eb;border-radius:4px;";
            box.appendChild(cnv);
            container.appendChild(box);

            const xDates = chunk.map(r => fmtDateIt(r.sample_date));
            const yVals = chunk.map(r => {
              const raw = r[cf.key];
              if (raw === null || raw === undefined || raw === "") return null;
              const num = Number(raw);
              return Number.isNaN(num) ? null : num;
            });
            const grpLbl = `${cf.label} — Blocco ${cIdx + 1} (${cIdx === 0 ? "1–5" : "6–10"})`;
            drawSingleOilChart(cnv, xDates, yVals, grpLbl, cf.color);
          });
        });
      }

      window.addEventListener("DOMContentLoaded", renderAllOilCharts);
      window.addEventListener("resize", renderAllOilCharts);
    })();
  </script>

  {% elif tab == 'pm_comp' %}
  <div class="section">
    <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
      <h2 style="margin:0;">Analisi Elemento: Compressione Differenziale Cilindri</h2>
      <span class="badge IN_SCADENZA">Ultima compressione: {{ pm_data.last_comp_dt }}</span>
    </div>
    <div class="sub">Storico rilievi di compressione differenziale (/80 PSI) per ciascun cilindro, correlato alle ore motore alla data del rilievo.</div>
    <div class="scroll" style="max-height:540px;">
      <table>
        <thead>
          <tr><th>Data</th><th>Ore Motore (da DB)</th><th>Luogo / WO</th><th>Cyl 1</th><th>Cyl 2</th><th>Cyl 3</th><th>Cyl 4</th><th>Cyl 5</th><th>Cyl 6</th><th>Min (/80)</th><th>Diff Max</th><th>Esito</th><th>Doc</th></tr>
        </thead>
        <tbody>
          {% for c in pm_data.compression_tests %}
          <tr>
            <td style="white-space:nowrap;"><strong>{{ fmt_dmy(c.test_date) }}</strong></td>
            <td><strong>{{ c.engine_hm }}</strong></td>
            <td>{{ c.location or '-' }} {% if c.wo_ref %}({{ c.wo_ref }}){% endif %}</td>
            <td>{{ c.cyl1_psi if c.cyl1_psi is not none else '-' }}</td>
            <td>{{ c.cyl2_psi if c.cyl2_psi is not none else '-' }}</td>
            <td>{{ c.cyl3_psi if c.cyl3_psi is not none else '-' }}</td>
            <td>{{ c.cyl4_psi if c.cyl4_psi is not none else '-' }}</td>
            <td>{{ c.cyl5_psi if c.cyl5_psi is not none else '-' }}</td>
            <td>{{ c.cyl6_psi if c.cyl6_psi is not none else '-' }}</td>
            <td><strong>{{ c.min_psi if c.min_psi is not none else '-' }}</strong></td>
            <td><strong>{{ c.max_diff_psi if c.max_diff_psi is not none else '-' }}</strong></td>
            <td>{{ c.test_outcome or '-' }}</td>
            <td>{% if c.doc_rel_path %}<a href="{{ url_for('serve_doc', rel_path=c.doc_rel_path) }}" target="_blank">File</a>{% else %}-{% endif %}</td>
          </tr>
          {% else %}
          <tr><td colspan="13">Nessun test di compressione disponibile.</td></tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>

  {% else %}
  <div class="section">
    <h2>Documenti con file su QNAP (primi 25)</h2>
    <div class="scroll">
      <table>
        <thead><tr><th>Sezione/Cat.</th><th>Titolo / Numero</th><th>Apri File</th></tr></thead>
        <tbody>
          {% for d in docs %}
          <tr>
            <td>{{ d.sec }}</td>
            <td>{{ d.title }}</td>
            <td>
              {% if d.link_type == 'nas_file' and d.link_target %}
                <a href="{{ url_for('serve_doc', rel_path=d.link_target) }}" target="_blank">{{ d.link_target }}</a>
              {% elif d.link_type == 'url' and d.link_target %}
                <a href="{{ d.link_target }}" target="_blank" rel="noopener noreferrer">Link esterno</a>
              {% else %}-{% endif %}
            </td>
          </tr>
          {% endfor %}
        </tbody>
      </table>
    </div>
  </div>
  {% endif %}
  {% endif %}
  <script>
    function syncStickyTwoRowHeaders() {
      document.querySelectorAll('table.sticky-two-row').forEach(tbl => {
        const firstRow = tbl.querySelector('thead tr:first-child');
        const secondRowThs = tbl.querySelectorAll('thead tr:nth-child(2) th');
        if (!firstRow || !secondRowThs.length) return;
        const h = firstRow.getBoundingClientRect().height;
        if (h > 0) {
          secondRowThs.forEach(th => { th.style.top = h + 'px'; });
        }
      });
    }
    window.addEventListener('DOMContentLoaded', syncStickyTwoRowHeaders);
    window.addEventListener('resize', syncStickyTwoRowHeaders);
  </script>
</body>
</html>
"""




def get_cht_diagnostics_analysis(telemetry_rows, date_from_str=None, date_to_str=None):
    return build_cht_diagnostics_series(
        telemetry_rows,
        fmt_dmy_fn=fmt_dmy,
        date_from_str=date_from_str,
        date_to_str=date_to_str,
    )


@app.route("/")
def index():
    raw_tab = request.args.get("tab")
    raw_mode = request.args.get("mode")
    if raw_mode in ("menu", "camo", "pm", "docs"):
        mode = raw_mode
    elif raw_tab in ("preventive_maintenance", "pm_cht", "pm_egt", "pm_power", "pm_oil_sys", "pm_elec", "pm_oil_lab", "pm_comp"):
        mode = "pm"
    elif raw_tab == "overview":
        mode = "docs"
    elif raw_tab:
        mode = "camo"
    else:
        mode = "menu"

    if mode == "pm":
        tab = raw_tab if raw_tab in ("preventive_maintenance", "pm_cht", "pm_egt", "pm_power", "pm_oil_sys", "pm_elec", "pm_oil_lab", "pm_comp") else "preventive_maintenance"
    elif mode == "docs":
        tab = "overview"
    elif mode == "camo":
        tab = raw_tab if (raw_tab and raw_tab not in ("preventive_maintenance", "overview")) else "logbook"
    else:
        tab = "menu"
    msg = request.args.get("msg")
    err = request.args.get("err")
    conn = get_db()
    counters = get_counters(conn)
    tasks = compute_tasks(conn, counters)

    raw_flights = conn.execute("SELECT * FROM flights ORDER BY flight_date ASC, id ASC").fetchall()
    running = 0
    enriched = []
    for rf in raw_flights:
        f_min = int(rf["flight_min"] or 0)
        running += f_min
        fuel_lh = None
        if rf["fuel_used"] is not None and f_min > 0:
            fuel_lh = float(rf["fuel_used"]) / (f_min / 60.0)
        d = dict(rf)
        d["running_min"] = running
        d["fuel_lh"] = fuel_lh
        enriched.append(d)
    flights = list(reversed(enriched))

    docs = []
    for r in conn.execute("SELECT section AS sec, title, link_type, link_target FROM documents WHERE link_target IS NOT NULL LIMIT 15"):
        item = dict(r)
        if item.get("link_type") == "url" and item.get("link_target"):
            item["link_target"] = resolve_external_web_url(item["link_target"], None, item.get("title"))
        docs.append(item)
    for r in conn.execute(
        "SELECT category AS sec, number, (COALESCE(number,'') || ' - ' || COALESCE(title,'')) AS title, link_type, link_target FROM directives WHERE link_target IS NOT NULL LIMIT 15"
    ):
        item = dict(r)
        if item.get("link_type") == "url" and item.get("link_target"):
            item["link_target"] = resolve_external_web_url(item["link_target"], item.get("number"), item.get("title"))
        docs.append(item)

    check_report = None
    check_params = None
    if request.args.get("chk_run") == "1":
        c_date = (request.args.get("chk_date") or "").strip() or None
        add_raw = (request.args.get("chk_add") or "").strip()
        abs_raw = (request.args.get("chk_abs") or "").strip()
        try:
            add_min = parse_hm_to_minutes(add_raw) if add_raw else 0
            abs_min = parse_hm_to_minutes(abs_raw) if abs_raw else None
            due_list, _, eff_date = project_tasks_at(conn, counters, c_date, add_min, abs_min)
            check_report = {
                "ref_date": eff_date,
                "add_hm_disp": fmt_hm(add_min) if add_raw else "0h 00m",
                "has_abs": abs_min is not None,
                "abs_hm_disp": fmt_hm(abs_min) if abs_min is not None else "-",
                "due_items": due_list,
            }
            check_params = {
                "check_date": c_date or "",
                "add_flight_hm": add_raw,
                "abs_counter_hm": abs_raw,
            }
        except Exception as e:
            err = f"Errore nel calcolo previsionale: {e}"
    glasair_sbs = get_glasair_sbs(conn, counters)
    engine_sbs = get_engine_sbs(conn, counters)
    engine_ads = get_engine_ads(conn, counters)
    propeller_sbs = get_propeller_sbs(conn, counters)
    propeller_ads = get_propeller_ads(conn, counters)
    wo_include_until = (request.args.get("wo_include_until") or "").strip()
    wo_until_date = (request.args.get("wo_until_date") or "").strip()
    effective_until_date = wo_until_date if wo_include_until == "1" and wo_until_date else None

    if effective_until_date:
        try:
            ref_d_tmp = datetime.date.fromisoformat(effective_until_date[:10])
            days_ahead = max(0, (ref_d_tmp - datetime.date.today()).days)
            # Stima conservativa ore volo aggiuntive in base ai giorni fino alla data selezionata (es. 0.5h/giorno su media stagionale)
            proj_add_min = int(days_ahead * 30)
            counters = {
                **counters,
                "airframe_min": int(counters["airframe_min"]) + proj_add_min,
                "engine_tsoh_min": int(counters["engine_tsoh_min"]) + proj_add_min,
                "engine_tosn_min": int(counters["engine_tosn_min"]) + proj_add_min,
                "prop_tsoh_min": int(counters["prop_tsoh_min"]) + proj_add_min,
            }
        except ValueError:
            pass

    wo_candidates = get_work_order_candidates(conn, counters, include_until_date_str=effective_until_date)
    pm_data = get_preventive_maintenance_data(conn)
    cht_from_q = (request.args.get("cht_from") or "").strip()
    cht_to_q = (request.args.get("cht_to") or "").strip()
    cht_analysis = get_cht_diagnostics_analysis(pm_data["telemetry"], cht_from_q, cht_to_q)
    conn.close()

    default_selected = [c["uid"] for c in wo_candidates if c["is_due"]]
    wo_date_raw = (request.args.get("wo_date") or datetime.date.today().isoformat()).strip()
    try:
        wo_date_disp = datetime.date.fromisoformat(wo_date_raw[:10]).strftime("%d-%m-%Y")
    except ValueError:
        wo_date_disp = wo_date_raw

    sel_param = (request.args.get("wo_sel") or "").strip()
    selected_uids = [x for x in sel_param.split(",") if x] if request.args.get("wo_custom") == "1" else default_selected

    overrides = {}
    ov_raw = (request.args.get("wo_ov") or "").strip()
    if ov_raw:
        try:
            overrides = json.loads(ov_raw)
        except Exception:
            overrides = {}

    extra_items = []
    ex_raw = (request.args.get("wo_ex") or "").strip()
    if ex_raw:
        try:
            extra_items = json.loads(ex_raw)
        except Exception:
            extra_items = []

    wo_ctx = {
        "wo_number": (request.args.get("wo_number") or "WO 04/2026").strip(),
        "wo_date": wo_date_raw[:10],
        "wo_date_disp": wo_date_disp,
        "wo_location": (request.args.get("wo_location") or "LIMF").strip(),
        "wo_owner": (request.args.get("wo_owner") or (counters["cfg"]["owner_name"] or "Diego Trevisan")).strip(),
        "wo_prepared_by": (request.form.get("wo_prepared_by") if False else (request.args.get("wo_prepared_by") or (counters["cfg"]["owner_name"] or "DIEGO TREVISAN"))).strip(),
        "wo_sign_ref": (request.args.get("wo_sign_ref") or "Sky Rider").strip(),
        "include_until": "1" if wo_include_until == "1" else "0",
        "until_date": wo_until_date[:10] if wo_until_date else "2026-12-31",
        "selected_uids": selected_uids,
        "overrides": overrides,
        "extra_items": extra_items,
    }

    sel_set = set(selected_uids)
    wo_sheet_groups = {
        "SCADENZE": [],
        "STRAORDINARIE": list(extra_items),
        "GLASAIR_AD_SB": [],
        "LYCOMING_AD_SB": [],
        "PROPELLER_AD_SB": [],
    }
    for c in wo_candidates:
        if (c["uid"] in sel_set and c["is_due"]) or (request.args.get("wo_custom") == "1" and c["uid"] in sel_set):
            ov = overrides.get(c["uid"], {})
            wo_sheet_groups[c["group"]].append({
                "ata": ov.get("ata", c["ata"]),
                "code": c["code"],
                "title": c["title"],
                "tipo": ov.get("tipo", c["action_type"]),
                "stato": ov.get("stato", c["stato_scadenza"]),
            })

    return render_template_string(
        HTML_TEMPLATE,
        fmt_dmy=fmt_dmy,
        mode=mode,
        tab=tab,
        counters=counters,
        tasks=tasks,
        glasair_sbs=glasair_sbs,
        engine_sbs=engine_sbs,
        engine_ads=engine_ads,
        propeller_sbs=propeller_sbs,
        propeller_ads=propeller_ads,
        wo_candidates=wo_candidates,
        wo_ctx=wo_ctx,
        wo_sheet_groups=wo_sheet_groups,
        pm_data=pm_data,
        cht_analysis=cht_analysis,
        flights=flights,
        docs=docs[:25],
        fmt_hm=fmt_hm,
        fmt_hm_input=fmt_hm_input,
        fmt_hhmm=fmt_hhmm,
        today=datetime.date.today().isoformat(),
        script_name=SCRIPT_NAME,
        msg=msg,
        err=err,
        check_report=check_report,
        check_params=check_params,
    )


@app.route("/save_general", methods=["POST"])
def save_general():
    try:
        eng_tsn_min = parse_hm_to_minutes(request.form.get("engine_tsn_offset_hm"))
        eng_tsoh_min = parse_hm_to_minutes(request.form.get("engine_tsoh_offset_hm"))
        prop_tsoh_min = parse_hm_to_minutes(request.form.get("prop_tsoh_offset_hm"))

        conn = get_db()
        conn.execute(
            """
            UPDATE aircraft_config SET
                aircraft_type = ?,
                registration = ?,
                kit_delivery_date = ?,
                kit_number = ?,
                building_year = ?,
                owner_name = ?,
                owner_address = ?,
                owner_email = ?,
                owner_phone = ?,
                engine_make = ?,
                engine_model = ?,
                engine_serial = ?,
                engine_tcds = ?,
                engine_last_oh_date = ?,
                engine_install_date = ?,
                engine_tsn_offset_min = ?,
                engine_tsoh_offset_min = ?,
                prop_make = ?,
                prop_model = ?,
                prop_serial = ?,
                prop_blade1 = ?,
                prop_blade2 = ?,
                prop_last_oh_date = ?,
                prop_install_date = ?,
                prop_tsoh_offset_min = ?
            WHERE id = 1
            """,
            (
                request.form.get("aircraft_type", "").strip() or None,
                request.form.get("registration", "").strip() or None,
                request.form.get("kit_delivery_date") or None,
                request.form.get("kit_number", "").strip() or None,
                request.form.get("building_year", "").strip() or None,
                request.form.get("owner_name", "").strip() or None,
                request.form.get("owner_address", "").strip() or None,
                request.form.get("owner_email", "").strip() or None,
                request.form.get("owner_phone", "").strip() or None,
                request.form.get("engine_make", "").strip() or None,
                request.form.get("engine_model", "").strip() or None,
                request.form.get("engine_serial", "").strip() or None,
                request.form.get("engine_tcds", "").strip() or None,
                request.form.get("engine_last_oh_date") or None,
                request.form.get("engine_install_date") or None,
                eng_tsn_min,
                eng_tsoh_min,
                request.form.get("prop_make", "").strip() or None,
                request.form.get("prop_model", "").strip() or None,
                request.form.get("prop_serial", "").strip() or None,
                request.form.get("prop_blade1", "").strip() or None,
                request.form.get("prop_blade2", "").strip() or None,
                request.form.get("prop_last_oh_date") or None,
                request.form.get("prop_install_date") or None,
                prop_tsoh_min,
            ),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="general", msg="Dati GENERAL salvati correttamente nel database."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="general", err=f"Errore salvataggio GENERAL: {e}"))


@app.route("/add_flight", methods=["POST"])
def add_flight():
    try:
        to_t = parse_hhmm_time(request.form.get("to_time"))
        lnd_t = parse_hhmm_time(request.form.get("lnd_time"))
        raw_hm = (request.form.get("flight_hm") or "").strip()
        if raw_hm:
            f_min = parse_hm_to_minutes(raw_hm)
        else:
            calc_min = compute_flight_min_from_times(to_t, lnd_t)
            if calc_min is None:
                return redirect(url_for("index", mode="camo", tab="logbook", err="Inserisci la durata (h:mm) oppure sia T/O che LND."))
            f_min = calc_min

        landings = int(request.form.get("landings") or 0)
        fuel_raw = (request.form.get("fuel_used") or "").strip().replace(",", ".")
        fuel_used = float(fuel_raw) if fuel_raw else None
        oil_raw = (request.form.get("oil_used") or "").strip().replace(",", ".")
        oil_used = float(oil_raw) if oil_raw else None

        conn = get_db()
        conn.execute(
            """INSERT INTO flights (flight_date, from_icao, to_icao, to_time, lnd_time, pilot, flight_min, landings, fuel_used, oil_used, notes)
               VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
            (
                request.form.get("flight_date"),
                (request.form.get("from_icao") or "").strip().upper() or None,
                (request.form.get("to_icao") or "").strip().upper() or None,
                to_t,
                lnd_t,
                (request.form.get("pilot") or "").strip() or None,
                f_min,
                landings,
                fuel_used,
                oil_used,
                (request.form.get("notes") or "").strip() or None,
            ),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="logbook", msg=f"Volo salvato ({fmt_hm(f_min)}). Contatori aggiornati."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="logbook", err=f"Errore salvataggio volo: {e}"))


@app.route("/delete_flight/<int:flight_id>", methods=["POST"])
def delete_flight(flight_id):
    try:
        conn = get_db()
        conn.execute("DELETE FROM flights WHERE id = ?", (flight_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="logbook", msg="Volo eliminato e contatori ricalcolati."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="logbook", err=f"Errore eliminazione volo: {e}"))


@app.route("/import_g3x", methods=["POST"])
def import_g3x():
    file = request.files.get("g3x_csv")
    if not file:
        return redirect(url_for("index", mode="camo", tab="logbook", err="Nessun file CSV selezionato."))
    try:
        raw = file.read().decode("utf-8", errors="ignore")
        lines = raw.splitlines()
        header_idx = 0
        for idx, line in enumerate(lines):
            if "Lcl Date" in line or "Date" in line:
                header_idx = idx
                break
        reader = csv.DictReader(io.StringIO("\n".join(lines[header_idx:])))
        dates, speeds, fuels = [], [], []
        for row in reader:
            d_val = (row.get("Lcl Date (UTC-0)") or row.get("Lcl Date") or row.get("Date") or "").strip()
            if d_val:
                dates.append(d_val)
            for k, v in row.items():
                if not v:
                    continue
                kl = k.lower()
                if "gnd spd" in kl or "ias" in kl:
                    try:
                        speeds.append(float(v))
                    except ValueError:
                        pass
                if "fuel used" in kl or "total fuel" in kl:
                    try:
                        fuels.append(float(v))
                    except ValueError:
                        pass

        moving_samples = sum(1 for s in speeds if s > 35.0)
        est_min = max(1, int(round(moving_samples / 60.0))) if moving_samples else 60
        f_date = dates[0][:10] if dates else datetime.date.today().isoformat()
        fuel_used = round(max(fuels) - min(fuels), 1) if len(fuels) >= 2 and max(fuels) >= min(fuels) else None

        conn = get_db()
        conn.execute(
            """INSERT INTO flights (flight_date, pilot, flight_min, landings, fuel_used, notes)
               VALUES (?, ?, ?, ?, ?, ?)""",
            (f_date, "G3X", est_min, 1, fuel_used, f"Importato da {file.filename} (verificare durata/ICAO)"),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="logbook", msg=f"CSV '{file.filename}' importato ({f_date}, durata stimata {fmt_hm(est_min)})."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="logbook", err=f"Errore lettura CSV G3X: {e}"))


@app.route("/check_scadenze", methods=["POST"])
def check_scadenze():
    c_date = (request.form.get("check_date") or "").strip()
    add_hm = (request.form.get("add_flight_hm") or "").strip()
    abs_hm = (request.form.get("abs_counter_hm") or "").strip()
    return redirect(
        url_for(
            "index",
            tab="scadenze",
            chk_run="1",
            chk_date=c_date,
            chk_add=add_hm,
            chk_abs=abs_hm,
        )
    )


@app.route("/apply_tasks_batch", methods=["POST"])
def apply_tasks_batch():
    try:
        task_ids = request.form.getlist("task_ids")
        if not task_ids:
            return redirect(url_for("index", mode="camo", tab="scadenze", err="Seleziona almeno una manutenzione da aggiornare."))
        applied_date = (request.form.get("applied_date") or "").strip() or None
        raw_hm = (request.form.get("applied_hm") or "").strip()
        common_min = parse_hm_to_minutes(raw_hm) if raw_hm else None
        use_per_task_ref = request.form.get("use_per_task_ref") == "1"
        applied_notes = (request.form.get("applied_notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        counters = get_counters(conn) if use_per_task_ref else None
        updated = 0
        for tid_raw in task_ids:
            tid = int(tid_raw)
            task_min = common_min
            if use_per_task_ref and counters is not None:
                t_row = conn.execute("SELECT counter_ref FROM maintenance_tasks WHERE id = ?", (tid,)).fetchone()
                t_ref = ((t_row["counter_ref"] if t_row else "airframe") or "airframe").strip().lower()
                task_min, _ = current_counter_for_ref(counters, t_ref)

            if applied_notes:
                conn.execute(
                    """
                    UPDATE maintenance_tasks
                    SET last_date = COALESCE(?, last_date),
                        last_counter_min = COALESCE(?, last_counter_min),
                        applied_notes = ?
                    WHERE id = ?
                    """,
                    (applied_date, task_min, applied_notes, tid),
                )
            else:
                conn.execute(
                    """
                    UPDATE maintenance_tasks
                    SET last_date = COALESCE(?, last_date),
                        last_counter_min = COALESCE(?, last_counter_min)
                    WHERE id = ?
                    """,
                    (applied_date, task_min, tid),
                )
            updated += 1
        conn.commit()
        conn.close()
        summary_hm = "contatore proprio di ciascuna voce" if use_per_task_ref else fmt_hm(common_min)
        return redirect(url_for("index", mode="camo", tab="scadenze", msg=f"Applied registrato su {updated} manutenzioni ({applied_date}, {summary_hm})."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="scadenze", err=f"Errore registrazione applied multipla: {e}"))


@app.route("/apply_task", methods=["POST"])
def apply_task():
    try:
        task_id = int(request.form.get("task_id"))
        applied_date = (request.form.get("applied_date") or "").strip() or None
        raw_hm = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(raw_hm) if raw_hm else None
        applied_notes = (request.form.get("applied_notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            UPDATE maintenance_tasks
            SET last_date = COALESCE(?, last_date),
                last_counter_min = COALESCE(?, last_counter_min),
                applied_notes = COALESCE(?, applied_notes)
            WHERE id = ?
            """,
            (applied_date, applied_min, applied_notes, task_id),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="scadenze", msg=f"Esecuzione (applied) registrata per scadenza #{task_id}."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="scadenze", err=f"Errore registrazione applied: {e}"))


@app.route("/add_task", methods=["POST"])
def add_task():
    try:
        task_name = (request.form.get("task_name") or "").strip()
        if not task_name:
            return redirect(url_for("index", mode="camo", tab="scadenze", err="Inserisci il nome della manutenzione."))
        counter_ref = (request.form.get("counter_ref") or "airframe").strip()
        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        td_raw = (request.form.get("tolerance_days") or "").strip()
        tolerance_days = int(td_raw) if td_raw != "" else None
        thm_raw = (request.form.get("tolerance_hm") or "").strip()
        tolerance_min = parse_hm_to_minutes(thm_raw) if thm_raw != "" else None

        last_date = (request.form.get("last_date") or "").strip() or None
        lhm_raw = (request.form.get("last_hm") or "").strip()
        last_counter_min = parse_hm_to_minutes(lhm_raw) if lhm_raw != "" else None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO maintenance_tasks
                (task_name, counter_ref, interval_days, interval_min, tolerance_days, tolerance_min, last_date, last_counter_min, notes)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (task_name, counter_ref, interval_days, interval_min, tolerance_days, tolerance_min, last_date, last_counter_min, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="scadenze", msg=f"Nuova scadenza '{task_name}' aggiunta."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="scadenze", err=f"Errore aggiunta scadenza: {e}"))


@app.route("/edit_task", methods=["POST"])
def edit_task():
    try:
        task_id = int(request.form.get("task_id"))
        task_name = (request.form.get("task_name") or "").strip()
        if not task_name:
            return redirect(url_for("index", mode="camo", tab="scadenze", err="Il nome della manutenzione non può essere vuoto."))
        counter_ref = (request.form.get("counter_ref") or "airframe").strip()

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        td_raw = (request.form.get("tolerance_days") or "").strip()
        tolerance_days = int(td_raw) if td_raw != "" else None
        thm_raw = (request.form.get("tolerance_hm") or "").strip()
        tolerance_min = parse_hm_to_minutes(thm_raw) if thm_raw != "" else None

        last_date = (request.form.get("last_date") or "").strip() or None
        lhm_raw = (request.form.get("last_hm") or "").strip()
        last_counter_min = parse_hm_to_minutes(lhm_raw) if lhm_raw != "" else None

        notes = (request.form.get("notes") or "").strip() or None
        applied_notes = (request.form.get("applied_notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            UPDATE maintenance_tasks
            SET task_name = ?, counter_ref = ?, interval_days = ?, interval_min = ?,
                tolerance_days = ?, tolerance_min = ?, last_date = ?, last_counter_min = ?,
                notes = ?, applied_notes = ?
            WHERE id = ?
            """,
            (task_name, counter_ref, interval_days, interval_min, tolerance_days, tolerance_min, last_date, last_counter_min, notes, applied_notes, task_id),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="scadenze", msg=f"Scadenza #{task_id} aggiornata."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="scadenze", err=f"Errore modifica scadenza: {e}"))


@app.route("/delete_task/<int:task_id>", methods=["POST"])
def delete_task(task_id):
    try:
        conn = get_db()
        conn.execute("DELETE FROM maintenance_tasks WHERE id = ?", (task_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="scadenze", msg=f"Scadenza #{task_id} eliminata."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="scadenze", err=f"Errore eliminazione scadenza: {e}"))


@app.route("/sync_glasair_sb_nas", methods=["POST"])
def sync_glasair_sb_nas():
    try:
        if not os.path.exists(EXCEL_PATH):
            return redirect(url_for("index", mode="camo", tab="glasair_sb", err=f"File Excel non trovato sulla NAS: {EXCEL_PATH}. Usa il caricamento manuale .xlsx."))
        conn = get_db()
        cnt, sname = sync_glasair_sb_from_workbook(conn, EXCEL_PATH)
        conn.close()
        return redirect(url_for("index", mode="camo", tab="glasair_sb", msg=f"Sincronizzate {cnt} voci dal foglio '{sname}' ({EXCEL_PATH})."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="glasair_sb", err=f"Errore sincronizzazione da NAS: {e}"))


@app.route("/import_glasair_sb_excel", methods=["POST"])
def import_glasair_sb_excel():
    file = request.files.get("sb_xlsx")
    if not file:
        return redirect(url_for("index", mode="camo", tab="glasair_sb", err="Nessun file Excel selezionato."))
    try:
        conn = get_db()
        cnt, sname = sync_glasair_sb_from_workbook(conn, io.BytesIO(file.read()))
        conn.close()
        return redirect(url_for("index", mode="camo", tab="glasair_sb", msg=f"Importate {cnt} voci dal foglio '{sname}'."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="glasair_sb", err=f"Errore importazione Excel Glasair SB: {e}"))


@app.route("/add_glasair_sb", methods=["POST"])
def add_glasair_sb():
    try:
        number = (request.form.get("number") or "").strip()
        title = (request.form.get("title") or "").strip()
        if not number and not title:
            return redirect(url_for("index", mode="camo", tab="glasair_sb", err="Inserisci almeno il numero o il titolo dello SB."))
        issue_date = (request.form.get("issue_date") or "").strip() or None
        ata = (request.form.get("ata") or "").strip() or None
        ac_model = (request.form.get("ac_model") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        bp_str = "1" if is_flag_one(request.form.get("building_phase")) else None
        wr_str = "1" if is_flag_one(request.form.get("when_required")) else None
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO directives
                (category, number, issue_date, ata, title, ac_model, none_reason, building_phase, when_required, once_flag,
                 interval_days, interval_min, applied_date, applied_min, notes)
            VALUES ('Glasair SB', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (number, issue_date, ata, title, ac_model, none_reason, bp_str, wr_str, once_str, interval_days, interval_min, applied_date, applied_min, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="glasair_sb", msg=f"Glasair SB '{number}' aggiunto."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="glasair_sb", err=f"Errore aggiunta Glasair SB: {e}"))


@app.route("/edit_glasair_sb", methods=["POST"])
def edit_glasair_sb():
    try:
        sb_id = int(request.form.get("sb_id"))
        number = (request.form.get("number") or "").strip() or None
        issue_date = (request.form.get("issue_date") or "").strip() or None
        ata = (request.form.get("ata") or "").strip() or None
        ac_model = (request.form.get("ac_model") or "").strip() or None
        title = (request.form.get("title") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        bp_str = "1" if is_flag_one(request.form.get("building_phase")) else None
        wr_str = "1" if is_flag_one(request.form.get("when_required")) else None
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        link_type = (request.form.get("link_type") or "nas_file").strip()
        link_target = (request.form.get("link_target") or "").strip() or None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            UPDATE directives
            SET number = ?, issue_date = ?, ata = ?, title = ?, ac_model = ?, none_reason = ?,
                building_phase = ?, when_required = ?, once_flag = ?,
                interval_days = ?, interval_min = ?, applied_date = ?, applied_min = ?,
                link_type = ?, link_target = ?, notes = ?
            WHERE id = ?
            """,
            (number, issue_date, ata, title, ac_model, none_reason, bp_str, wr_str, once_str, interval_days, interval_min, applied_date, applied_min, link_type, link_target, notes, sb_id),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="glasair_sb", msg=f"Glasair SB #{sb_id} aggiornato."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="glasair_sb", err=f"Errore modifica Glasair SB: {e}"))


@app.route("/delete_glasair_sb/<int:sb_id>", methods=["POST"])
def delete_glasair_sb(sb_id):
    try:
        conn = get_db()
        conn.execute("DELETE FROM directives WHERE id = ?", (sb_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="glasair_sb", msg=f"Glasair SB #{sb_id} eliminato."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="glasair_sb", err=f"Errore eliminazione Glasair SB: {e}"))


@app.route("/sync_engine_sb_nas", methods=["POST"])
def sync_engine_sb_nas():
    try:
        if not os.path.exists(EXCEL_PATH):
            return redirect(url_for("index", mode="camo", tab="engine_sb", err=f"File Excel non trovato sulla NAS: {EXCEL_PATH}. Usa il caricamento manuale .xlsx."))
        conn = get_db()
        cnt, sname = sync_engine_sb_from_workbook(conn, EXCEL_PATH)
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_sb", msg=f"Sincronizzate {cnt} voci dal foglio '{sname}' ({EXCEL_PATH})."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_sb", err=f"Errore sincronizzazione ENGINE SB da NAS: {e}"))


@app.route("/import_engine_sb_excel", methods=["POST"])
def import_engine_sb_excel():
    file = request.files.get("eng_sb_xlsx")
    if not file:
        return redirect(url_for("index", mode="camo", tab="engine_sb", err="Nessun file Excel selezionato."))
    try:
        conn = get_db()
        cnt, sname = sync_engine_sb_from_workbook(conn, io.BytesIO(file.read()))
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_sb", msg=f"Importate {cnt} voci dal foglio '{sname}'."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_sb", err=f"Errore importazione Excel ENGINE SB: {e}"))


@app.route("/add_engine_sb", methods=["POST"])
def add_engine_sb():
    try:
        number = (request.form.get("number") or "").strip()
        title = (request.form.get("title") or "").strip()
        if not number and not title:
            return redirect(url_for("index", mode="camo", tab="engine_sb", err="Inserisci almeno il numero o il titolo dello SB."))
        issue_date = (request.form.get("issue_date") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO directives
                (category, number, issue_date, title, none_reason, when_required, once_flag,
                 interval_days, interval_min, applied_date, applied_min, notes)
            VALUES ('ENGINE_SB', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (number, issue_date, title, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_sb", msg=f"ENGINE SB '{number}' aggiunto."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_sb", err=f"Errore aggiunta ENGINE SB: {e}"))


@app.route("/edit_engine_sb", methods=["POST"])
def edit_engine_sb():
    try:
        sb_id = int(request.form.get("sb_id"))
        number = (request.form.get("number") or "").strip() or None
        issue_date = (request.form.get("issue_date") or "").strip() or None
        title = (request.form.get("title") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        link_type = (request.form.get("link_type") or "nas_file").strip()
        link_target = (request.form.get("link_target") or "").strip() or None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            UPDATE directives
            SET number = ?, issue_date = ?, title = ?, none_reason = ?,
                when_required = ?, once_flag = ?,
                interval_days = ?, interval_min = ?, applied_date = ?, applied_min = ?,
                link_type = ?, link_target = ?, notes = ?
            WHERE id = ?
            """,
            (number, issue_date, title, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, link_type, link_target, notes, sb_id),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_sb", msg=f"ENGINE SB #{sb_id} aggiornato."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_sb", err=f"Errore modifica ENGINE SB: {e}"))


@app.route("/delete_engine_sb/<int:sb_id>", methods=["POST"])
def delete_engine_sb(sb_id):
    try:
        conn = get_db()
        conn.execute("DELETE FROM directives WHERE id = ?", (sb_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_sb", msg=f"ENGINE SB #{sb_id} eliminato."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_sb", err=f"Errore eliminazione ENGINE SB: {e}"))


@app.route("/sync_engine_ad_nas", methods=["POST"])
def sync_engine_ad_nas():
    try:
        if not os.path.exists(EXCEL_PATH):
            return redirect(url_for("index", mode="camo", tab="engine_ad", err=f"File Excel non trovato sulla NAS: {EXCEL_PATH}. Usa il caricamento manuale .xlsx."))
        conn = get_db()
        cnt, sname = sync_engine_ad_from_workbook(conn, EXCEL_PATH)
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_ad", msg=f"Sincronizzate {cnt} voci dal foglio '{sname}' ({EXCEL_PATH})."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_ad", err=f"Errore sincronizzazione ENGINE AD da NAS: {e}"))


@app.route("/import_engine_ad_excel", methods=["POST"])
def import_engine_ad_excel():
    file = request.files.get("eng_ad_xlsx")
    if not file:
        return redirect(url_for("index", mode="camo", tab="engine_ad", err="Nessun file Excel selezionato."))
    try:
        conn = get_db()
        cnt, sname = sync_engine_ad_from_workbook(conn, io.BytesIO(file.read()))
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_ad", msg=f"Importate {cnt} voci dal foglio '{sname}'."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_ad", err=f"Errore importazione Excel ENGINE AD: {e}"))


@app.route("/add_engine_ad", methods=["POST"])
def add_engine_ad():
    try:
        number = (request.form.get("number") or "").strip() or None
        easa_ref = (request.form.get("easa_ref") or "").strip() or None
        sb_ref = (request.form.get("sb_ref") or "").strip() or None
        title = (request.form.get("title") or "").strip()
        if not any((number, easa_ref, sb_ref, title)):
            return redirect(url_for("index", mode="camo", tab="engine_ad", err="Inserisci almeno un riferimento o il titolo della AD."))
        issue_date = (request.form.get("issue_date") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO directives
                (category, number, issue_date, title, faa_ref, easa_ref, sb_ref, none_reason, when_required, once_flag,
                 interval_days, interval_min, applied_date, applied_min, notes)
            VALUES ('ENGINE_AD', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (number, issue_date, title, number, easa_ref, sb_ref, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_ad", msg=f"ENGINE AD '{number or easa_ref or title}' aggiunta."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_ad", err=f"Errore aggiunta ENGINE AD: {e}"))


@app.route("/edit_engine_ad", methods=["POST"])
def edit_engine_ad():
    try:
        ad_id = int(request.form.get("ad_id"))
        number = (request.form.get("number") or "").strip() or None
        issue_date = (request.form.get("issue_date") or "").strip() or None
        easa_ref = (request.form.get("easa_ref") or "").strip() or None
        sb_ref = (request.form.get("sb_ref") or "").strip() or None
        title = (request.form.get("title") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        link_type = (request.form.get("link_type") or "url").strip()
        link_target = (request.form.get("link_target") or "").strip() or None
        easa_link = (request.form.get("easa_link") or "").strip() or None
        sb_link = (request.form.get("sb_link") or "").strip() or None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            UPDATE directives
            SET number = ?, faa_ref = ?, issue_date = ?, easa_ref = ?, sb_ref = ?, title = ?, none_reason = ?,
                when_required = ?, once_flag = ?,
                interval_days = ?, interval_min = ?, applied_date = ?, applied_min = ?,
                link_type = ?, link_target = ?, easa_link = ?, sb_link = ?, notes = ?
            WHERE id = ?
            """,
            (number, number, issue_date, easa_ref, sb_ref, title, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, link_type, link_target, easa_link, sb_link, notes, ad_id),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_ad", msg=f"ENGINE AD #{ad_id} aggiornata."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_ad", err=f"Errore modifica ENGINE AD: {e}"))


@app.route("/delete_engine_ad/<int:ad_id>", methods=["POST"])
def delete_engine_ad(ad_id):
    try:
        conn = get_db()
        conn.execute("DELETE FROM directives WHERE id = ?", (ad_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="engine_ad", msg=f"ENGINE AD #{ad_id} eliminata."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="engine_ad", err=f"Errore eliminazione ENGINE AD: {e}"))


@app.route("/sync_propeller_sb_nas", methods=["POST"])
def sync_propeller_sb_nas():
    try:
        if not os.path.exists(EXCEL_PATH):
            return redirect(url_for("index", mode="camo", tab="propeller_sb", err=f"File Excel non trovato sulla NAS: {EXCEL_PATH}. Usa il caricamento manuale .xlsx."))
        conn = get_db()
        cnt, sname = sync_propeller_sb_from_workbook(conn, EXCEL_PATH)
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_sb", msg=f"Sincronizzate {cnt} voci dal foglio '{sname}' ({EXCEL_PATH})."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_sb", err=f"Errore sincronizzazione PROPELLER SB da NAS: {e}"))


@app.route("/import_propeller_sb_excel", methods=["POST"])
def import_propeller_sb_excel():
    file = request.files.get("prop_sb_xlsx")
    if not file:
        return redirect(url_for("index", mode="camo", tab="propeller_sb", err="Nessun file Excel selezionato."))
    try:
        conn = get_db()
        cnt, sname = sync_propeller_sb_from_workbook(conn, io.BytesIO(file.read()))
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_sb", msg=f"Importate {cnt} voci dal foglio '{sname}'."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_sb", err=f"Errore importazione Excel PROPELLER SB: {e}"))


@app.route("/add_propeller_sb", methods=["POST"])
def add_propeller_sb():
    try:
        number = (request.form.get("number") or "").strip()
        title = (request.form.get("title") or "").strip()
        if not number and not title:
            return redirect(url_for("index", mode="camo", tab="propeller_sb", err="Inserisci almeno il numero o il titolo dello SB."))
        issue_date = (request.form.get("issue_date") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO directives
                (category, number, issue_date, title, none_reason, when_required, once_flag,
                 interval_days, interval_min, applied_date, applied_min, notes)
            VALUES ('PROPELLER_SB', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (number, issue_date, title, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_sb", msg=f"PROPELLER SB '{number}' aggiunto."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_sb", err=f"Errore aggiunta PROPELLER SB: {e}"))


@app.route("/edit_propeller_sb", methods=["POST"])
def edit_propeller_sb():
    try:
        sb_id = int(request.form.get("sb_id"))
        number = (request.form.get("number") or "").strip() or None
        issue_date = (request.form.get("issue_date") or "").strip() or None
        title = (request.form.get("title") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        link_type = (request.form.get("link_type") or "url").strip()
        link_target = (request.form.get("link_target") or "").strip() or None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            UPDATE directives
            SET number = ?, issue_date = ?, title = ?, none_reason = ?,
                when_required = ?, once_flag = ?,
                interval_days = ?, interval_min = ?, applied_date = ?, applied_min = ?,
                link_type = ?, link_target = ?, notes = ?
            WHERE id = ?
            """,
            (number, issue_date, title, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, link_type, link_target, notes, sb_id),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_sb", msg=f"PROPELLER SB #{sb_id} aggiornato."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_sb", err=f"Errore modifica PROPELLER SB: {e}"))


@app.route("/delete_propeller_sb/<int:sb_id>", methods=["POST"])
def delete_propeller_sb(sb_id):
    try:
        conn = get_db()
        conn.execute("DELETE FROM directives WHERE id = ?", (sb_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_sb", msg=f"PROPELLER SB #{sb_id} eliminato."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_sb", err=f"Errore eliminazione PROPELLER SB: {e}"))


@app.route("/sync_propeller_ad_nas", methods=["POST"])
def sync_propeller_ad_nas():
    try:
        if not os.path.exists(EXCEL_PATH):
            return redirect(url_for("index", mode="camo", tab="propeller_ad", err=f"File Excel non trovato sulla NAS: {EXCEL_PATH}. Usa il caricamento manuale .xlsx."))
        conn = get_db()
        cnt, sname = sync_propeller_ad_from_workbook(conn, EXCEL_PATH)
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_ad", msg=f"Sincronizzate {cnt} voci dal foglio '{sname}' ({EXCEL_PATH})."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_ad", err=f"Errore sincronizzazione PROPELLER AD da NAS: {e}"))


@app.route("/import_propeller_ad_excel", methods=["POST"])
def import_propeller_ad_excel():
    file = request.files.get("prop_ad_xlsx")
    if not file:
        return redirect(url_for("index", mode="camo", tab="propeller_ad", err="Nessun file Excel selezionato."))
    try:
        conn = get_db()
        cnt, sname = sync_propeller_ad_from_workbook(conn, io.BytesIO(file.read()))
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_ad", msg=f"Importate {cnt} voci dal foglio '{sname}'."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_ad", err=f"Errore importazione Excel PROPELLER AD: {e}"))


@app.route("/add_propeller_ad", methods=["POST"])
def add_propeller_ad():
    try:
        number = (request.form.get("number") or "").strip() or None
        easa_ref = (request.form.get("easa_ref") or "").strip() or None
        sb_ref = (request.form.get("sb_ref") or "").strip() or None
        title = (request.form.get("title") or "").strip()
        if not any((number, easa_ref, sb_ref, title)):
            return redirect(url_for("index", mode="camo", tab="propeller_ad", err="Inserisci almeno un riferimento o il titolo della AD."))
        issue_date = (request.form.get("issue_date") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO directives
                (category, number, issue_date, title, faa_ref, easa_ref, sb_ref, none_reason, when_required, once_flag,
                 interval_days, interval_min, applied_date, applied_min, notes)
            VALUES ('PROPELLER_AD', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (number, issue_date, title, number, easa_ref, sb_ref, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_ad", msg=f"PROPELLER AD '{number or easa_ref or title}' aggiunta."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_ad", err=f"Errore aggiunta PROPELLER AD: {e}"))


@app.route("/edit_propeller_ad", methods=["POST"])
def edit_propeller_ad():
    try:
        ad_id = int(request.form.get("ad_id"))
        number = (request.form.get("number") or "").strip() or None
        issue_date = (request.form.get("issue_date") or "").strip() or None
        easa_ref = (request.form.get("easa_ref") or "").strip() or None
        sb_ref = (request.form.get("sb_ref") or "").strip() or None
        title = (request.form.get("title") or "").strip() or None
        none_reason = (request.form.get("none_reason") or "").strip() or None
        wr_raw = (request.form.get("when_required") or "").strip()
        wr_val = "1" if is_flag_one(wr_raw) else (wr_raw or None)
        once_str = "1" if is_flag_one(request.form.get("once_flag")) else None

        d_raw = (request.form.get("interval_days") or "").strip()
        interval_days = int(d_raw) if d_raw != "" else None
        hm_raw = (request.form.get("interval_hm") or "").strip()
        interval_min = parse_hm_to_minutes(hm_raw) if hm_raw != "" else None

        applied_date = (request.form.get("applied_date") or "").strip() or None
        app_hm_raw = (request.form.get("applied_hm") or "").strip()
        applied_min = parse_hm_to_minutes(app_hm_raw) if app_hm_raw else None
        link_type = (request.form.get("link_type") or "url").strip()
        link_target = (request.form.get("link_target") or "").strip() or None
        easa_link = (request.form.get("easa_link") or "").strip() or None
        sb_link = (request.form.get("sb_link") or "").strip() or None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            UPDATE directives
            SET number = ?, faa_ref = ?, issue_date = ?, easa_ref = ?, sb_ref = ?, title = ?, none_reason = ?,
                when_required = ?, once_flag = ?,
                interval_days = ?, interval_min = ?, applied_date = ?, applied_min = ?,
                link_type = ?, link_target = ?, easa_link = ?, sb_link = ?, notes = ?
            WHERE id = ?
            """,
            (number, number, issue_date, easa_ref, sb_ref, title, none_reason, wr_val, once_str, interval_days, interval_min, applied_date, applied_min, link_type, link_target, easa_link, sb_link, notes, ad_id),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_ad", msg=f"PROPELLER AD #{ad_id} aggiornata."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_ad", err=f"Errore modifica PROPELLER AD: {e}"))


@app.route("/delete_propeller_ad/<int:ad_id>", methods=["POST"])
def delete_propeller_ad(ad_id):
    try:
        conn = get_db()
        conn.execute("DELETE FROM directives WHERE id = ?", (ad_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="camo", tab="propeller_ad", msg=f"PROPELLER AD #{ad_id} eliminata."))
    except Exception as e:
        return redirect(url_for("index", mode="camo", tab="propeller_ad", err=f"Errore eliminazione PROPELLER AD: {e}"))


@app.route("/generate_work_order", methods=["POST"])
def generate_work_order():
    inc_until = "1" if request.form.get("wo_include_until") == "1" else "0"
    until_dt = (request.form.get("wo_until_date") or "").strip()
    is_recalc = (request.form.get("wo_action") == "recalc")

    selected_uids = request.form.getlist("selected_uids")
    overrides = {}
    for k, v in request.form.items():
        if k.startswith("ata_"):
            uid = k[4:]
            overrides.setdefault(uid, {})["ata"] = v.strip()
        elif k.startswith("tipo_"):
            uid = k[5:]
            overrides.setdefault(uid, {})["tipo"] = v.strip()
        elif k.startswith("stato_"):
            uid = k[6:]
            overrides.setdefault(uid, {})["stato"] = v.strip()

    ex_atas = request.form.getlist("extra_ata")
    ex_comps = request.form.getlist("extra_comp")
    ex_tipos = request.form.getlist("extra_tipo")
    ex_statos = request.form.getlist("extra_stato")
    extra_items = []
    for idx_e, (a_v, c_v, t_v) in enumerate(zip(ex_atas, ex_comps, ex_tipos)):
        if c_v.strip():
            s_v = ex_statos[idx_e].strip() if idx_e < len(ex_statos) else ""
            extra_items.append({"ata": a_v.strip(), "comp": c_v.strip(), "tipo": t_v.strip() or "CHECK", "stato": s_v or "STRAORDINARIA"})

    return redirect(
        url_for(
            "index",
            tab="work_order",
            wo_custom="0" if is_recalc else "1",
            wo_include_until=inc_until,
            wo_until_date=until_dt,
            wo_number=(request.form.get("wo_number") or "").strip(),
            wo_date=(request.form.get("wo_date") or "").strip(),
            wo_location=(request.form.get("wo_location") or "").strip(),
            wo_owner=(request.form.get("wo_owner") or "").strip(),
            wo_prepared_by=(request.form.get("wo_prepared_by") or "").strip(),
            wo_sign_ref=(request.form.get("wo_sign_ref") or "").strip(),
            wo_sel=",".join(selected_uids),
            wo_ov=json.dumps(overrides, ensure_ascii=False),
            wo_ex=json.dumps(extra_items, ensure_ascii=False),
            msg=(
                f"Scadenze ricalcolate fino al {until_dt} ed elenco aggiornato."
                if is_recalc and inc_until == "1" and until_dt
                else "Work Order aggiornato in anteprima: puoi stamparlo o salvarlo in PDF."
            ),
        )
    )


@app.route("/export_work_order_docx", methods=["POST"])
def export_work_order_docx():
    from flask import send_file
    try:
        from docx import Document
        from docx.shared import Inches, Pt
        from docx.enum.text import WD_ALIGN_PARAGRAPH
        from docx.enum.table import WD_TABLE_ALIGNMENT
        from docx.oxml import OxmlElement
        from docx.oxml.ns import qn
    except ImportError:
        import subprocess, sys
        try:
            subprocess.check_call([sys.executable, "-m", "pip", "install", "python-docx"])
            from docx import Document
            from docx.shared import Inches, Pt
            from docx.enum.text import WD_ALIGN_PARAGRAPH
            from docx.enum.table import WD_TABLE_ALIGNMENT
            from docx.oxml import OxmlElement
            from docx.oxml.ns import qn
        except Exception as inst_err:
            return redirect(url_for("index", mode="camo", tab="work_order", err=f"Installazione automatica di python-docx fallita ({inst_err}). Esegui nel prompt: pip install python-docx"))

    conn = get_db()
    counters = get_counters(conn)
    inc_until = "1" if request.form.get("wo_include_until") == "1" else "0"
    until_dt = (request.form.get("wo_until_date") or "").strip()
    eff_until = until_dt if inc_until == "1" and until_dt else None
    if eff_until:
        try:
            ref_d_tmp = datetime.date.fromisoformat(eff_until[:10])
            days_ahead = max(0, (ref_d_tmp - datetime.date.today()).days)
            proj_add_min = int(days_ahead * 30)
            counters = {
                **counters,
                "airframe_min": int(counters["airframe_min"]) + proj_add_min,
                "engine_tsoh_min": int(counters["engine_tsoh_min"]) + proj_add_min,
                "engine_tosn_min": int(counters["engine_tosn_min"]) + proj_add_min,
                "prop_tsoh_min": int(counters["prop_tsoh_min"]) + proj_add_min,
            }
        except ValueError:
            pass
    wo_candidates = get_work_order_candidates(conn, counters, include_until_date_str=eff_until)
    conn.close()

    wo_number = (request.form.get("wo_number") or "WO 04/2026").strip()
    wo_date_raw = (request.form.get("wo_date") or datetime.date.today().isoformat()).strip()
    try:
        wo_date_disp = datetime.date.fromisoformat(wo_date_raw[:10]).strftime("%d-%m-%Y")
    except ValueError:
        wo_date_disp = wo_date_raw
    wo_location = (request.form.get("wo_location") or "LIMF").strip()
    wo_owner = (request.form.get("wo_owner") or (counters["cfg"]["owner_name"] or "Diego Trevisan")).strip()
    wo_prepared_by = (request.form.get("wo_prepared_by") or (counters["cfg"]["owner_name"] or "DIEGO TREVISAN")).strip()
    wo_sign_ref = (request.form.get("wo_sign_ref") or "Sky Rider").strip()

    sel_set = set(request.form.getlist("selected_uids"))
    groups = {
        "SCADENZE": [],
        "STRAORDINARIE": [],
        "GLASAIR_AD_SB": [],
        "LYCOMING_AD_SB": [],
        "PROPELLER_AD_SB": [],
    }
    for c in wo_candidates:
        if c["uid"] in sel_set:
            ata_v = (request.form.get(f"ata_{c['uid']}") or c["ata"]).strip()
            tipo_v = (request.form.get(f"tipo_{c['uid']}") or c["action_type"]).strip()
            stato_v = (request.form.get(f"stato_{c['uid']}") or c["stato_scadenza"]).strip()
            label_v = f"{c['code']} {c['title']}".strip() if (c["code"] and not c["code"].startswith("#")) else c["title"]
            groups[c["group"]].append((ata_v, label_v, tipo_v, stato_v))

    ex_statos = request.form.getlist("extra_stato")
    for idx_e, (a_v, c_v, t_v) in enumerate(zip(request.form.getlist("extra_ata"), request.form.getlist("extra_comp"), request.form.getlist("extra_tipo"))):
        if c_v.strip():
            s_v = ex_statos[idx_e].strip() if idx_e < len(ex_statos) else ""
            groups["STRAORDINARIE"].append((a_v.strip(), c_v.strip(), t_v.strip() or "CHECK", s_v or "STRAORDINARIA"))

    from docx.shared import RGBColor
    from docx.enum.table import WD_ALIGN_VERTICAL

    NAVY_DARK = RGBColor(0x13, 0x29, 0x4B)
    SLATE_TEXT = RGBColor(0x1F, 0x29, 0x37)
    MUTED_TEXT = RGBColor(0x47, 0x55, 0x69)
    WHITE = RGBColor(0xFF, 0xFF, 0xFF)

    def _shd(cell, fill_hex):
        tcPr = cell._tc.get_or_add_tcPr()
        for existing in tcPr.findall(qn('w:shd')):
            tcPr.remove(existing)
        shd = OxmlElement('w:shd')
        shd.set(qn('w:val'), 'clear')
        shd.set(qn('w:color'), 'auto')
        shd.set(qn('w:fill'), fill_hex)
        tcPr.append(shd)

    def _mar(cell, top=65, bottom=65, left=95, right=95):
        tcPr = cell._tc.get_or_add_tcPr()
        for existing in tcPr.findall(qn('w:tcMar')):
            tcPr.remove(existing)
        tcMar = OxmlElement('w:tcMar')
        for m, val in [('top', top), ('bottom', bottom), ('left', left), ('right', right)]:
            node = OxmlElement(f'w:{m}')
            node.set(qn('w:w'), str(val))
            node.set(qn('w:type'), 'dxa')
            tcMar.append(node)
        tcPr.append(tcMar)

    def _borders(table, border_color="1E3A5F", sz="6"):
        tblPr = table._tbl.tblPr
        for existing in tblPr.findall(qn('w:tblBorders')):
            tblPr.remove(existing)
        borders = OxmlElement('w:tblBorders')
        for b_name in ('top', 'left', 'bottom', 'right', 'insideH', 'insideV'):
            b = OxmlElement(f'w:{b_name}')
            b.set(qn('w:val'), 'single')
            b.set(qn('w:sz'), sz)
            b.set(qn('w:space'), '0')
            b.set(qn('w:color'), border_color)
            borders.append(b)
        tblPr.append(borders)

    def _widths(table, w_list):
        table.autofit = False
        tblGrid = table._tbl.tblGrid
        for g in list(tblGrid):
            tblGrid.remove(g)
        for w in w_list:
            g = OxmlElement('w:gridCol')
            g.set(qn('w:w'), str(int(w.inches * 1440)))
            tblGrid.append(g)
        for row in table.rows:
            for idx, w in enumerate(w_list):
                row.cells[idx].width = w

    def _no_split(row):
        trPr = row._tr.get_or_add_trPr()
        if trPr.find(qn('w:cantSplit')) is None:
            trPr.append(OxmlElement('w:cantSplit'))

    def _repeat_hdr(row):
        trPr = row._tr.get_or_add_trPr()
        if trPr.find(qn('w:tblHeader')) is None:
            trPr.append(OxmlElement('w:tblHeader'))

    doc = Document()
    for sec in doc.sections:
        sec.top_margin = Inches(0.55)
        sec.bottom_margin = Inches(0.55)
        sec.left_margin = Inches(0.6)
        sec.right_margin = Inches(0.6)
        hp = sec.header.paragraphs[0]
        hp.alignment = WD_ALIGN_PARAGRAPH.CENTER
        hp.paragraph_format.space_before = Pt(0)
        hp.paragraph_format.space_after = Pt(4)
        hr1 = hp.add_run(f"{counters['cfg']['registration'] or 'I-SKRD'} — {counters['cfg']['aircraft_type'] or 'GLASAIR III'}  |  {wo_number}")
        hr1.font.name = "Arial"
        hr1.font.size = Pt(8.5)
        hr1.font.bold = True
        hr1.font.color.rgb = NAVY_DARK

        fp = sec.footer.paragraphs[0]
        fp.alignment = WD_ALIGN_PARAGRAPH.CENTER
        fp.paragraph_format.space_before = Pt(4)
        fp.paragraph_format.space_after = Pt(0)
        r_l = fp.add_run(f"{wo_number}  •  Pagina ")
        r_l.font.name = "Arial"
        r_l.font.size = Pt(8.5)
        r_l.font.bold = True
        r_l.font.color.rgb = NAVY_DARK
        fld_pg = OxmlElement('w:fldSimple')
        fld_pg.set(qn('w:instr'), 'PAGE')
        fp._p.append(fld_pg)
        r_m = fp.add_run(" di ")
        r_m.font.name = "Arial"
        r_m.font.size = Pt(8.5)
        r_m.font.color.rgb = MUTED_TEXT
        fld_tot = OxmlElement('w:fldSimple')
        fld_tot.set(qn('w:instr'), 'NUMPAGES')
        fp._p.append(fld_tot)

    doc.styles['Normal'].font.name = 'Arial'
    doc.styles['Normal'].font.size = Pt(9.5)
    doc.styles['Normal'].font.color.rgb = SLATE_TEXT

    hdr_tbl = doc.add_table(rows=3, cols=4)
    hdr_tbl.alignment = WD_TABLE_ALIGNMENT.CENTER
    _borders(hdr_tbl, "1E3A5F", "8")
    _widths(hdr_tbl, [Inches(1.55), Inches(3.05), Inches(0.95), Inches(1.75)])
    for r in hdr_tbl.rows:
        _no_split(r)
        for cell in r.cells:
            _mar(cell, 70, 70, 100, 100)
            cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER

    c_ac = hdr_tbl.cell(0, 0).merge(hdr_tbl.cell(2, 0))
    _shd(c_ac, "13294B")
    p_ac = c_ac.paragraphs[0]
    p_ac.alignment = WD_ALIGN_PARAGRAPH.CENTER
    r_t1 = p_ac.add_run(f"{counters['cfg']['aircraft_type'] or 'Glasair III'}\n")
    r_t1.bold = True
    r_t1.font.size = Pt(14)
    r_t1.font.color.rgb = WHITE
    r_t2 = p_ac.add_run(f"{counters['cfg']['registration'] or 'I-SKRD'}")
    r_t2.bold = True
    r_t2.font.size = Pt(12)
    r_t2.font.color.rgb = RGBColor(0xBF, 0xDB, 0xFE)

    c_t = hdr_tbl.cell(0, 1).merge(hdr_tbl.cell(1, 1))
    _shd(c_t, "EBF3FA")
    p_t = c_t.paragraphs[0]
    p_t.alignment = WD_ALIGN_PARAGRAPH.CENTER
    r_title = p_t.add_run("ORDINE DI LAVORO")
    r_title.bold = True
    r_title.font.size = Pt(14)
    r_title.font.color.rgb = NAVY_DARK

    c_p = hdr_tbl.cell(2, 1)
    _shd(c_p, "F8FAFC")
    p_p = c_p.paragraphs[0]
    p_p.alignment = WD_ALIGN_PARAGRAPH.CENTER
    r_pl1 = p_p.add_run("PILOTA PROPRIETARIO\n")
    r_pl1.bold = True
    r_pl1.font.size = Pt(8)
    r_pl1.font.color.rgb = MUTED_TEXT
    r_pl2 = p_p.add_run(wo_owner)
    r_pl2.bold = True
    r_pl2.font.size = Pt(10.5)
    r_pl2.font.color.rgb = SLATE_TEXT

    for idx_m, (k_m, v_m, b_m) in enumerate([("Numero", wo_number, True), ("Data:", wo_date_disp, False), ("Luogo", wo_location, True)]):
        ck = hdr_tbl.cell(idx_m, 2)
        cv = hdr_tbl.cell(idx_m, 3)
        _shd(ck, "DBEAFE")
        _shd(cv, "FFFFFF")
        pk = ck.paragraphs[0]
        pk.alignment = WD_ALIGN_PARAGRAPH.CENTER
        rk = pk.add_run(k_m)
        rk.bold = True
        rk.font.size = Pt(9.5)
        rk.font.color.rgb = NAVY_DARK
        pv = cv.paragraphs[0]
        pv.alignment = WD_ALIGN_PARAGRAPH.CENTER
        rv = pv.add_run(fmt_dmy(v_m))
        rv.bold = b_m
        rv.font.size = Pt(10)
        rv.font.color.rgb = SLATE_TEXT

    doc.add_paragraph().paragraph_format.space_after = Pt(4)

    cnt_tbl = doc.add_table(rows=4, cols=7)
    cnt_tbl.alignment = WD_TABLE_ALIGNMENT.CENTER
    _borders(cnt_tbl, "1E3A5F", "6")
    _widths(cnt_tbl, [Inches(0.95), Inches(1.00), Inches(1.40), Inches(1.10), Inches(0.85), Inches(0.90), Inches(1.00)])
    _repeat_hdr(cnt_tbl.rows[0])
    _no_split(cnt_tbl.rows[0])
    for c_i, h_t in enumerate(["", "", "TIPO", "S/N", "MARCHE", "ORE DUR", "ORE TOT"]):
        cell = cnt_tbl.cell(0, c_i)
        _shd(cell, "13294B")
        _mar(cell, 70, 70, 75, 75)
        cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER
        p = cell.paragraphs[0]
        p.alignment = WD_ALIGN_PARAGRAPH.CENTER
        r = p.add_run(h_t)
        r.bold = True
        r.font.size = Pt(10.5)
        r.font.color.rgb = WHITE

    rows_cnt = [
        ("CELLULA", "", counters["cfg"]["aircraft_type"] or "Glasair III", counters["cfg"]["kit_number"] or "-", counters["cfg"]["registration"] or "I-SKRD", fmt_hm_input(counters["airframe_min"]), fmt_hm_input(counters["airframe_min"])),
        ("MOTORE", counters["cfg"]["engine_make"] or "LYCOMING", counters["cfg"]["engine_model"] or "IO-540-K1G5", counters["cfg"]["engine_serial"] or "-", "", fmt_hm_input(counters["engine_tsoh_min"]), fmt_hm_input(counters["engine_tosn_min"])),
        ("ELICA", counters["cfg"]["prop_make"] or "HARTZELL", counters["cfg"]["prop_model"] or "HC-C2YK-1BF/F8475J-4", counters["cfg"]["prop_serial"] or "-", "", fmt_hm_input(counters["prop_tsoh_min"]), fmt_hm_input(counters["prop_tsoh_min"])),
    ]
    for r_i, r_vals in enumerate(rows_cnt, start=1):
        _no_split(cnt_tbl.rows[r_i])
        bg_c = "F8FAFC" if r_i % 2 == 1 else "FFFFFF"
        for c_i, val in enumerate(r_vals):
            cell = cnt_tbl.cell(r_i, c_i)
            _shd(cell, "EBF3FA" if c_i == 0 else bg_c)
            _mar(cell, 60, 60, 75, 75)
            cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER
            p = cell.paragraphs[0]
            p.alignment = WD_ALIGN_PARAGRAPH.CENTER
            run = p.add_run(str(val))
            run.font.size = Pt(9.5) if c_i == 0 else Pt(8.5)
            run.font.color.rgb = NAVY_DARK if c_i == 0 else SLATE_TEXT
            if c_i == 0 or c_i >= 5:
                run.bold = True

    doc.add_paragraph().paragraph_format.space_after = Pt(5)

    flat_ops = [("BANNER", "", "DESCRIZIONE DELLE OPERAZIONI RICHIESTE", "", "")]
    for g_key, g_lbl in [("SCADENZE", "SCADENZE"), ("STRAORDINARIE", "OPERAZIONI STRAORDINARIE"), ("GLASAIR_AD_SB", "GLASAIR AD SB"), ("LYCOMING_AD_SB", "LYCOMING AD SB"), ("PROPELLER_AD_SB", "PROPELLER AD SB")]:
        if groups[g_key]:
            flat_ops.append(("GROUP", "", g_lbl, "", ""))
            for a_v, c_v, t_v, s_v in groups[g_key]:
                flat_ops.append(("ITEM", a_v, c_v, t_v, s_v))

    ops_tbl = doc.add_table(rows=len(flat_ops) + 1, cols=4)
    ops_tbl.alignment = WD_TABLE_ALIGNMENT.CENTER
    _borders(ops_tbl, "1E3A5F", "6")
    _widths(ops_tbl, [Inches(0.72), Inches(3.73), Inches(1.45), Inches(1.40)])
    _repeat_hdr(ops_tbl.rows[0])
    _no_split(ops_tbl.rows[0])
    for c_i, h_t in enumerate(["ATA", "COMPONENTE / SPECIFICA RICHIESTA", "TIPO", "STATO"]):
        cell = ops_tbl.cell(0, c_i)
        _shd(cell, "13294B")
        _mar(cell, 70, 70, 80, 80)
        cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER
        p = cell.paragraphs[0]
        p.alignment = WD_ALIGN_PARAGRAPH.CENTER
        r = p.add_run(h_t)
        r.bold = True
        r.font.size = Pt(10.5)
        r.font.color.rgb = WHITE

    item_num = 0
    for r_i, (kind, a_v, c_v, t_v, s_v) in enumerate(flat_ops, start=1):
        _no_split(ops_tbl.rows[r_i])
        if kind == "ITEM":
            item_num += 1
            bg_o = "F8FAFC" if item_num % 2 == 0 else "FFFFFF"
        elif kind == "GROUP":
            bg_o = "DBEAFE"
        else:
            bg_o = "EBF3FA"
        for c_i, val in enumerate([a_v, c_v, t_v, s_v]):
            cell = ops_tbl.cell(r_i, c_i)
            _shd(cell, bg_o)
            _mar(cell, 65 if kind != "ITEM" else 55, 65 if kind != "ITEM" else 55, 80, 80)
            cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER
            p = cell.paragraphs[0]
            p.alignment = WD_ALIGN_PARAGRAPH.LEFT if c_i == 1 else WD_ALIGN_PARAGRAPH.CENTER
            run = p.add_run(fmt_dmy(val))
            if kind in ("BANNER", "GROUP"):
                run.bold = True
                run.font.size = Pt(10)
                run.font.color.rgb = NAVY_DARK
            else:
                run.font.size = Pt(9.5) if c_i == 0 else (Pt(9) if c_i == 1 else Pt(8.5))
                run.font.color.rgb = SLATE_TEXT
                if c_i in (0, 3):
                    run.bold = True

    doc.add_paragraph().paragraph_format.space_after = Pt(5)

    sign_tbl = doc.add_table(rows=1, cols=2)
    sign_tbl.alignment = WD_TABLE_ALIGNMENT.CENTER
    _borders(sign_tbl, "1E3A5F", "6")
    _widths(sign_tbl, [Inches(4.50), Inches(2.80)])
    _no_split(sign_tbl.rows[0])

    cs1, cs2 = sign_tbl.cell(0, 0), sign_tbl.cell(0, 1)
    _shd(cs1, "F8FAFC")
    _shd(cs2, "F8FAFC")
    _mar(cs1, 80, 80, 110, 110)
    _mar(cs2, 80, 80, 110, 110)

    p_f = cs1.paragraphs[0]
    p_f.alignment = WD_ALIGN_PARAGRAPH.CENTER
    rs1 = p_f.add_run("PREPARATO DA:\n")
    rs1.bold = True
    rs1.font.size = Pt(9)
    rs1.font.color.rgb = NAVY_DARK
    rs2 = p_f.add_run(f"{wo_prepared_by}\n")
    rs2.bold = True
    rs2.font.size = Pt(10.5)
    rs2.font.color.rgb = SLATE_TEXT
    rs3 = p_f.add_run(wo_sign_ref)
    rs3.font.size = Pt(8.5)
    rs3.font.color.rgb = MUTED_TEXT

    p_r = cs2.paragraphs[0]
    p_r.alignment = WD_ALIGN_PARAGRAPH.CENTER
    rr1 = p_r.add_run("RIFERIMENTO ORDINE\n")
    rr1.bold = True
    rr1.font.size = Pt(9)
    rr1.font.color.rgb = NAVY_DARK
    rr2 = p_r.add_run(wo_number)
    rr2.bold = True
    rr2.font.size = Pt(11)
    rr2.font.color.rgb = SLATE_TEXT

    buf = io.BytesIO()
    doc.save(buf)
    buf.seek(0)
    safe_name = re.sub(r"[^A-Za-z0-9_-]+", "_", wo_number) or "Work_Order"
    return send_file(buf, as_attachment=True, download_name=f"{safe_name}_{counters['cfg']['registration'] or 'I-SKRD'}.docx", mimetype="application/vnd.openxmlformats-officedocument.wordprocessingml.document")


def _insert_pm_g3x_parsed(conn, parsed, skip_duplicates=False):
    src_name = parsed.get("source_file")
    if skip_duplicates and src_name:
        exists = conn.execute(
            "SELECT id FROM pm_telemetry_logs WHERE source_file = ? LIMIT 1",
            (src_name,),
        ).fetchone()
        if exists:
            return False, None

    # Compute baseline delta % on CHT max compared to historical mean if available
    baseline_row = conn.execute(
        "SELECT AVG(cht_max_c) AS avg_cht FROM pm_telemetry_logs WHERE cht_max_c IS NOT NULL AND cht_max_c > 0"
    ).fetchone()
    avg_cht = float(baseline_row["avg_cht"]) if (baseline_row and baseline_row["avg_cht"] is not None) else None
    cht_val = parsed.get("cht_max_c")
    if avg_cht and avg_cht > 0 and cht_val is not None:
        delta_pct = round(((cht_val - avg_cht) / avg_cht) * 100.0, 1)
    else:
        delta_pct = 0.0

    alert_lvl = evaluate_pm_three_levels(
        cht_val,
        parsed.get("egt_max_c"),
        parsed.get("op_psi"),
        parsed.get("ot_c"),
        parsed.get("bus_v"),
        delta_pct,
        False,
    )

    conn.execute(
        """
        INSERT INTO pm_telemetry_logs
            (recorded_at, flight_phase, altitude_ft, oat_c, rpm, map_inhg, ff_gph,
             cht_max_c, egt_max_c, op_psi, ot_c, bus_v, current_a,
             baseline_delta_pct, multi_source_confirm, alert_level, source_file, from_icao, to_icao, cht_phases_json, cht_diag_json)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """,
        (
            parsed.get("recorded_at"),
            parsed.get("flight_phase"),
            parsed.get("altitude_ft"),
            parsed.get("oat_c"),
            parsed.get("rpm"),
            parsed.get("map_inhg"),
            parsed.get("ff_gph"),
            cht_val,
            parsed.get("egt_max_c"),
            parsed.get("op_psi"),
            parsed.get("ot_c"),
            parsed.get("bus_v"),
            parsed.get("current_a"),
            delta_pct,
            0,
            alert_lvl,
            src_name,
            parsed.get("from_icao"),
            parsed.get("to_icao"),
            parsed.get("cht_phases_json"),
            parsed.get("cht_diag_json"),
        ),
    )
    return True, alert_lvl


@app.route("/import_pm_g3x_single", methods=["POST"])
def import_pm_g3x_single():
    file = request.files.get("g3x_single_csv")
    if not file or not file.filename:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err="Nessun file CSV G3X selezionato."))
    try:
        raw_text = file.read().decode("utf-8", errors="ignore")
        parsed = _parse_g3x_csv_for_pm(raw_text, file.filename)
        if not parsed:
            return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Impossibile leggere parametri motore validi da '{file.filename}'."))
        conn = get_db()
        ensure_schema(conn)
        inserted, alert_lvl = _insert_pm_g3x_parsed(conn, parsed, skip_duplicates=False)
        conn.commit()
        conn.close()
        return redirect(
            url_for(
                "index",
                mode="pm",
                tab="preventive_maintenance",
                msg=f"Volo singolo '{file.filename}' importato ({parsed['recorded_at']}) — Esito: {alert_lvl}.",
            )
        )
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore importazione volo singolo G3X: {e}"))


@app.route("/import_pm_g3x_batch", methods=["POST"])
def import_pm_g3x_batch():
    files = request.files.getlist("g3x_archive_files")
    if not files or all(not f.filename for f in files):
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err="Nessun file CSV o ZIP selezionato."))
    skip_dup = request.form.get("skip_duplicates") == "1"
    try:
        conn = get_db()
        ensure_schema(conn)
        imported_cnt = 0
        skipped_dup_cnt = 0
        invalid_cnt = 0

        for f in files:
            fname = (f.filename or "").strip()
            if not fname:
                continue
            low = fname.lower()
            if low.endswith(".zip"):
                data_bytes = f.read()
                with zipfile.ZipFile(io.BytesIO(data_bytes)) as zf:
                    for zinfo in sorted(zf.infolist(), key=lambda z: z.filename):
                        if zinfo.is_dir():
                            continue
                        zname = os.path.basename(zinfo.filename)
                        if not zname.lower().endswith(".csv") or zname.startswith("._"):
                            continue
                        raw_txt = zf.read(zinfo.filename).decode("utf-8", errors="ignore")
                        parsed = _parse_g3x_csv_for_pm(raw_txt, zname)
                        if not parsed:
                            invalid_cnt += 1
                            continue
                        ok_ins, _ = _insert_pm_g3x_parsed(conn, parsed, skip_duplicates=skip_dup)
                        if ok_ins:
                            imported_cnt += 1
                        else:
                            skipped_dup_cnt += 1
            elif low.endswith(".csv"):
                raw_txt = f.read().decode("utf-8", errors="ignore")
                parsed = _parse_g3x_csv_for_pm(raw_txt, os.path.basename(fname))
                if not parsed:
                    invalid_cnt += 1
                    continue
                ok_ins, _ = _insert_pm_g3x_parsed(conn, parsed, skip_duplicates=skip_dup)
                if ok_ins:
                    imported_cnt += 1
                else:
                    skipped_dup_cnt += 1

        conn.commit()
        conn.close()
        summary_msg = f"Archivio G3X elaborato: {imported_cnt} voli importati"
        if skipped_dup_cnt:
            summary_msg += f", {skipped_dup_cnt} duplicati saltati"
        if invalid_cnt:
            summary_msg += f", {invalid_cnt} file non validi/vuoti"
        summary_msg += "."
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", msg=summary_msg))
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore importazione serie voli G3X: {e}"))

@app.route("/add_pm_oil_analysis", methods=["POST"])
def add_pm_oil_analysis():
    try:
        analysis_no = (request.form.get("analysis_no") or "").strip() or None
        sample_date = (request.form.get("sample_date") or "").strip() or datetime.date.today().isoformat()
        lubricant = (request.form.get("lubricant") or "").strip() or None
        visc_100c = _opt_float(request.form.get("visc_100c"))
        visc_40c = _opt_float(request.form.get("visc_40c"))
        visc_index = _opt_float(request.form.get("visc_index"))
        density_15c = _opt_float(request.form.get("density_15c"))
        p_ppm = _opt_float(request.form.get("p_ppm"))
        ca_ppm = _opt_float(request.form.get("ca_ppm"))
        zn_ppm = _opt_float(request.form.get("zn_ppm"))
        mg_ppm = _opt_float(request.form.get("mg_ppm"))
        al_ppm = _opt_float(request.form.get("al_ppm"))
        cr_ppm = _opt_float(request.form.get("cr_ppm"))
        fe_ppm = _opt_float(request.form.get("fe_ppm"))
        cu_ppm = _opt_float(request.form.get("cu_ppm"))
        pb_ppm = _opt_float(request.form.get("pb_ppm"))
        si_ppm = _opt_float(request.form.get("si_ppm"))
        lab_notes = (request.form.get("lab_notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        doc_file = request.files.get("oil_doc_file")
        doc_rel = _save_uploaded_pm_doc(
            conn,
            doc_file,
            "Analisi_Olio",
            "Analisi Olio",
            f"Analisi Olio {analysis_no or ''} ({sample_date})".strip(),
        )

        conn.execute(
            """
            INSERT INTO pm_oil_analyses (
                analysis_no, sample_date, lubricant, visc_100c, visc_40c, visc_index, density_15c,
                p_ppm, ca_ppm, zn_ppm, mg_ppm, al_ppm, cr_ppm, fe_ppm, cu_ppm, pb_ppm, si_ppm,
                lab_notes, doc_rel_path
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                analysis_no, sample_date, lubricant, visc_100c, visc_40c, visc_index, density_15c,
                p_ppm, ca_ppm, zn_ppm, mg_ppm, al_ppm, cr_ppm, fe_ppm, cu_ppm, pb_ppm, si_ppm,
                lab_notes, doc_rel,
            ),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", msg="Analisi olio motore salvata nel DB."))
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore salvataggio analisi olio: {e}"))


@app.route("/add_pm_compression_test", methods=["POST"])
def add_pm_compression_test():
    try:
        test_date = (request.form.get("test_date") or "").strip() or datetime.date.today().isoformat()
        location = (request.form.get("location") or "").strip() or None
        wo_ref = (request.form.get("wo_ref") or "").strip() or None
        cyls = [
            _opt_float(request.form.get("cyl1_psi")),
            _opt_float(request.form.get("cyl2_psi")),
            _opt_float(request.form.get("cyl3_psi")),
            _opt_float(request.form.get("cyl4_psi")),
            _opt_float(request.form.get("cyl5_psi")),
            _opt_float(request.form.get("cyl6_psi")),
        ]
        valid_c = [v for v in cyls if v is not None]
        min_psi = min(valid_c) if valid_c else None
        max_diff = round(max(valid_c) - min(valid_c), 1) if len(valid_c) >= 2 else None
        notes = (request.form.get("notes") or "").strip() or None
        if notes:
            outcome = notes
        elif valid_c:
            passed = (min_psi is not None and min_psi >= 70.0) and (max_diff is None or max_diff <= 10.0)
            outcome = "PASS" if passed else "CHECK / VERIFICA"
        else:
            outcome = "-"

        conn = get_db()
        ensure_schema(conn)
        eng_min = get_engine_minutes_at_date(conn, test_date)
        doc_file = request.files.get("comp_doc_file")
        doc_rel = _save_uploaded_pm_doc(
            conn,
            doc_file,
            "Compressione_Cilindri",
            "Compressione Cilindri",
            f"Compressione Cilindri ({test_date})",
        )

        conn.execute(
            """
            INSERT INTO pm_compression_tests (
                test_date, engine_min, location, wo_ref,
                cyl1_psi, cyl2_psi, cyl3_psi, cyl4_psi, cyl5_psi, cyl6_psi,
                min_psi, max_diff_psi, test_outcome, notes, doc_rel_path
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                test_date, eng_min, location, wo_ref,
                cyls[0], cyls[1], cyls[2], cyls[3], cyls[4], cyls[5],
                min_psi, max_diff, outcome, notes, doc_rel,
            ),
        )
        conn.commit()
        conn.close()
        return redirect(
            url_for(
                "index",
                mode="pm",
                tab="preventive_maintenance",
                msg=f"Test compressione cilindri salvato (ore motore alla data {test_date}: {fmt_hm(eng_min)}).",
            )
        )
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore salvataggio compressione cilindri: {e}"))

@app.route("/add_pm_task", methods=["POST"])
def add_pm_task():
    try:
        asset_sub = (request.form.get("asset_subsystem") or "").strip()
        title = (request.form.get("task_title") or "").strip()
        if not asset_sub or not title:
            return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err="Inserisci asset/sottosistema e attività."))
        crit = (request.form.get("criteria_type") or "condition").strip()
        int_days = _opt_int(request.form.get("interval_days"))
        int_hm_raw = (request.form.get("interval_hm") or "").strip()
        int_min = parse_hm_to_minutes(int_hm_raw) if int_hm_raw else None
        rule = (request.form.get("condition_rule") or "").strip() or None
        last_dt = (request.form.get("last_done_date") or "").strip() or None
        last_hm_raw = (request.form.get("last_done_hm") or "").strip()
        last_min = parse_hm_to_minutes(last_hm_raw) if last_hm_raw else None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO pm_tasks
                (asset_subsystem, task_title, criteria_type, interval_days, interval_min,
                 condition_rule, last_done_date, last_done_min, notes)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (asset_sub, title, crit, int_days, int_min, rule, last_dt, last_min, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", msg="Attività preventiva/CBM salvata."))
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore salvataggio attività PM: {e}"))


@app.route("/add_pm_telemetry", methods=["POST"])
def add_pm_telemetry():
    try:
        rec_at = (request.form.get("recorded_at") or "").strip() or datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
        phase = (request.form.get("flight_phase") or "").strip() or None
        alt_ft = _opt_int(request.form.get("altitude_ft"))
        oat_c = _opt_float(request.form.get("oat_c"))
        rpm = _opt_float(request.form.get("rpm"))
        map_inhg = _opt_float(request.form.get("map_inhg"))
        ff_gph = _opt_float(request.form.get("ff_gph"))
        cht_max = _opt_float(request.form.get("cht_max_c"))
        egt_max = _opt_float(request.form.get("egt_max_c"))
        op_psi = _opt_float(request.form.get("op_psi"))
        ot_c = _opt_float(request.form.get("ot_c"))
        delta_pct = _opt_float(request.form.get("baseline_delta_pct"))
        if delta_pct is None:
            delta_pct = 0.0
        corr_flag = 1 if request.form.get("multi_source_confirm") == "1" else 0

        bus_v = None
        curr_a = None
        raw_bc = (request.form.get("bus_and_curr") or "").replace("V", "").replace("A", "").strip()
        if "/" in raw_bc:
            p1, p2 = raw_bc.split("/", 1)
            bus_v = _opt_float(p1)
            curr_a = _opt_float(p2)
        elif raw_bc:
            bus_v = _opt_float(raw_bc)

        alert_lvl = evaluate_pm_three_levels(
            cht_max, egt_max, op_psi, ot_c, bus_v, delta_pct, bool(corr_flag)
        )

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO pm_telemetry_logs
                (recorded_at, flight_phase, altitude_ft, oat_c, rpm, map_inhg, ff_gph,
                 cht_max_c, egt_max_c, op_psi, ot_c, bus_v, current_a,
                 baseline_delta_pct, multi_source_confirm, alert_level)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                rec_at, phase, alt_ft, oat_c, rpm, map_inhg, ff_gph,
                cht_max, egt_max, op_psi, ot_c, bus_v, curr_a,
                delta_pct, corr_flag, alert_lvl,
            ),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", msg=f"Rilevazione registrata — Esito: {alert_lvl}."))
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore salvataggio telemetria PM: {e}"))


@app.route("/add_pm_oil", methods=["POST"])
def add_pm_oil():
    try:
        s_date = (request.form.get("sample_date") or "").strip() or datetime.date.today().isoformat()
        eng_hm_raw = (request.form.get("engine_hm") or "").strip()
        eng_min = parse_hm_to_minutes(eng_hm_raw) if eng_hm_raw else None
        burn_qph = _opt_float(request.form.get("oil_burn_qph"))
        dil_pct = _opt_float(request.form.get("fuel_dilution_pct"))
        fe_ppm = _opt_float(request.form.get("fe_ppm"))
        al_ppm = _opt_float(request.form.get("al_ppm"))

        cu_ppm = pb_ppm = cr_ppm = None
        raw_m = (request.form.get("cu_pb_cr") or "").strip()
        if raw_m:
            mp = [x.strip() for x in raw_m.split("/")]
            if len(mp) >= 1:
                cu_ppm = _opt_float(mp[0])
            if len(mp) >= 2:
                pb_ppm = _opt_float(mp[1])
            if len(mp) >= 3:
                cr_ppm = _opt_float(mp[2])

        debris = (request.form.get("filter_debris") or "").strip() or None
        notes = (request.form.get("notes") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO pm_oil_inspections
                (sample_date, engine_hours_min, oil_burn_qph, fe_ppm, al_ppm,
                 cu_ppm, pb_ppm, cr_ppm, fuel_dilution_pct, filter_debris, notes)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (s_date, eng_min, burn_qph, fe_ppm, al_ppm, cu_ppm, pb_ppm, cr_ppm, dil_pct, debris, notes),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", msg="Controllo olio / filtro salvato."))
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore salvataggio controllo olio: {e}"))


@app.route("/add_pm_finding", methods=["POST"])
def add_pm_finding():
    try:
        f_date = (request.form.get("finding_date") or "").strip() or datetime.date.today().isoformat()
        insp_type = (request.form.get("inspection_type") or "borescope").strip()
        area = (request.form.get("cylinder_or_area") or "").strip() or None
        summary = (request.form.get("summary") or "").strip()
        if not summary:
            return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err="Inserisci una sintesi del riscontro."))
        corr = 1 if request.form.get("correlated_flag") == "1" else 0
        action_t = (request.form.get("action_taken") or "").strip() or None

        conn = get_db()
        ensure_schema(conn)
        conn.execute(
            """
            INSERT INTO pm_condition_findings
                (finding_date, inspection_type, cylinder_or_area, summary, correlated_flag, action_taken)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (f_date, insp_type, area, summary, corr, action_t),
        )
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", msg="Ispezione mirata registrata."))
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore salvataggio ispezione: {e}"))


@app.route("/delete_pm_telemetry_by_date", methods=["POST"])
def delete_pm_telemetry_by_date():
    target_dt = (request.form.get("target_date") or "2024-09-04").strip()[:10]
    try:
        conn = get_db()
        ensure_schema(conn)
        cur = conn.execute(
            "DELETE FROM pm_telemetry_logs WHERE SUBSTR(TRIM(COALESCE(recorded_at, '')), 1, 10) = ?",
            (target_dt,),
        )
        deleted_cnt = cur.rowcount
        conn.commit()
        conn.close()
        return redirect(
            url_for(
                "index",
                mode="pm",
                tab="pm_cht",
                msg=f"Eliminati {deleted_cnt} record di telemetria per la data {fmt_dmy(target_dt)} ({target_dt}) dal database.",
            )
        )
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="pm_cht", err=f"Errore eliminazione record data {target_dt}: {e}"))


@app.route("/delete_pm_item/<table_name>/<int:item_id>", methods=["POST"])
def delete_pm_item(table_name, item_id):
    allowed = {"pm_tasks", "pm_telemetry_logs", "pm_oil_inspections", "pm_condition_findings", "pm_oil_analyses", "pm_compression_tests"}
    if table_name not in allowed:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err="Tabella non valida."))
    try:
        conn = get_db()
        conn.execute(f"DELETE FROM {table_name} WHERE id = ?", (item_id,))
        conn.commit()
        conn.close()
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", msg="Voce eliminata."))
    except Exception as e:
        return redirect(url_for("index", mode="pm", tab="preventive_maintenance", err=f"Errore eliminazione: {e}"))

@app.route("/doc/<path:rel_path>")
def serve_doc(rel_path):
    safe_rel = os.path.normpath(rel_path).replace("\\", "/")
    if safe_rel.startswith(".."):
        return "Percorso non valido", 400
    full_path = os.path.join(DOCS_ROOT, safe_rel)
    if not os.path.exists(full_path):
        return f"File non trovato sulla NAS: {full_path}", 404
    directory = os.path.dirname(full_path)
    filename = os.path.basename(full_path)
    return send_from_directory(directory, filename)


def ensure_python_docx():
    try:
        import docx  # noqa: F401
        return True
    except ImportError:
        import subprocess, sys
        try:
            print("python-docx non trovato: installazione automatica in corso...")
            subprocess.check_call([sys.executable, "-m", "pip", "install", "python-docx"])
            import docx  # noqa: F401
            print("python-docx installato correttamente.")
            return True
        except Exception as e:
            print(f"Avviso: impossibile installare automaticamente python-docx ({e}).")
            return False


if __name__ == "__main__":
    ensure_python_docx()
    app.run(host="0.0.0.0", port=5050, debug=False)
