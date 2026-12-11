"""Serial compilation and kernel replay of the complete adjacent-window certificate.

Run inside `lake env` so each serial child inherits the locked dependency paths.
--prepare fills missing local artifacts only; it is not acceptance timing.
The default recompiles every local import into a clean overlay, once per run.
"""

import argparse
import datetime as dt
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import time

import psutil

from benchmark_paired_em import measure, sha256

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".lake/build/lib/lean"


def closure(target):
    ordered, seen = [], set()

    def visit(module):
        path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
        if module in seen or not path.exists():
            return
        seen.add(module)
        for dep in re.findall(r"^(?:(?:public|private|meta) )?import ([A-Za-z0-9_.]+)",
                              path.read_text(encoding="utf-8"), re.M):
            visit(dep)
        ordered.append((module, path))

    visit(target)
    return ordered


def candidate_summary():
    table = ROOT / "PackedTable/W000001/P0000.lean"
    text = table.read_text(encoding="utf-8")
    pages = re.findall(r"⟨(\d+), 0x([0-9a-f]+)⟩", text)
    if "pageRows 100 0 pages" not in text or not pages:
        raise ValueError("unexpected frozen coordinate format")
    rows, previous = [], 0
    for count, packed in pages:
        word = int(packed, 16)
        for _ in range(int(count)):
            digit = word % (1 << 100)
            lo = previous + (digit >> 16) + 1
            hi = lo + (digit & 65535) + 1
            rows.append((lo, hi))
            previous, word = hi, word >> 100
        if word:
            raise ValueError("nonempty remainder in packed page")
    rows = rows[:809]
    if len(rows) != 809 or len(set(rows)) != 809:
        raise ValueError("invalid candidate count")
    windows = []
    for lo, hi, selected in [(1175, 1184, rows[792:800]),
                             (1184, 1194, rows[800:809])]:
        if not all(lo*(1 << 80) < a < b < hi*(1 << 80) for a, b in selected):
            raise ValueError("candidate lies outside its window")
        if not all(a[1] < b[0] for a, b in zip(selected, selected[1:])):
            raise ValueError("overlapping candidates")
        windows.append(dict(lo=lo, hi=hi, distinct_zeros=len(selected),
                            first_q80=[str(v) for v in selected[0]],
                            last_q80=[str(v) for v in selected[-1]],
                            max_isolation_width_ticks=max(b-a for a, b in selected)))
    return dict(windows=windows, table_sha256=sha256(table),
                q80_denominator=str(1 << 80))


def enable_paired_tail(source):
    lines = source.splitlines(keepends=True)
    end = 0
    while end < len(lines) and lines[end].startswith("import "):
        end += 1
    if end == 0:
        raise ValueError("paired fixture has no imports")
    lines.insert(end, "set_option hello094.pairedEMTail true\n")
    return "".join(lines)


def main():
    start = time.perf_counter()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true")
    parser.add_argument("--paired", action="store_true")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--lean-bin", type=Path, required=True)
    args = parser.parse_args()
    lean = str(args.lean_bin / ("lean.exe" if os.name == "nt" else "lean"))
    checker = str(args.lean_bin / ("leanchecker.exe" if os.name == "nt" else "leanchecker"))
    candidate = candidate_summary()
    modules = closure("AdjacentWindowStageTwo")
    if args.list:
        for module, path in modules:
            obj = BUILD.joinpath(*module.split(".")).with_suffix(".olean")
            print("cached" if obj.exists() else "MISSING", module, path.stat().st_size)
        return
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    out = (args.out or ROOT / ".lake/adjacent-window-validation" / stamp).resolve()
    out.mkdir(parents=True, exist_ok=True)
    overlay = out / "artifacts"
    overlay.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    search = [p for p in env.get("LEAN_PATH", "").split(os.pathsep)
              if args.prepare or Path(p).resolve() != BUILD.resolve()]
    env["LEAN_PATH"] = os.pathsep.join([str(overlay), *search])
    records = []
    inputs = {}
    paired_modules = []
    try:
        for module, path in modules:
            inputs[str(path.relative_to(ROOT))] = sha256(path)
            relative = Path(*module.split("."))
            cached = BUILD.joinpath(relative).with_suffix(".olean")
            if args.prepare and cached.exists():
                continue
            obj = cached if args.prepare else overlay.joinpath(relative).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            source = path
            if args.paired and "HighEndpointTactic" not in module:
                text = path.read_text(encoding="utf-8")
                if re.search(r"^\s+q80_(?:window_batch|packed_pairs|high_em|band_em|window_em)\b", text, re.M):
                    text = enable_paired_tail(text)
                    source = overlay.joinpath(relative).with_suffix(".lean")
                    source.parent.mkdir(parents=True, exist_ok=True)
                    source.write_text(text, encoding="utf-8")
                    paired_modules.append(module)
            cmd = [lean, "-j1", f"--root={overlay if source != path else ROOT}",
                   "-o", str(obj), str(source)]
            print(f"compile {module}", flush=True)
            record = dict(module=module, phase="compile",
                          **measure(cmd, out / f"{module}-compile.log", env))
            records.append(record)
            (out / "partial.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
            print(json.dumps(record), flush=True)
        if args.prepare:
            print(f"Preparation complete: {out}", flush=True)
            return
        # Serial replay avoids leanchecker's default concurrent prefix checking.
        for module, _ in modules:
            print(f"replay {module}", flush=True)
            record = dict(module=module, phase="replay",
                          **measure([checker, "-v", module],
                                    out / f"{module}-replay.log", env))
            records.append(record)
            (out / "partial.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
        elapsed = time.perf_counter() - start
        sizes = []
        for module, source in modules:
            obj = overlay.joinpath(*module.split(".")).with_suffix(".olean")
            sizes.append(dict(module=module, source_bytes=source.stat().st_size,
                              olean_bytes=obj.stat().st_size, olean_sha256=sha256(obj)))
        result = dict(status="passed", paired=args.paired, wall_s=elapsed,
                      distinct_zeros=sum(w["distinct_zeros"] for w in candidate["windows"]),
                      seconds_per_zero=elapsed/sum(w["distinct_zeros"] for w in candidate["windows"]),
                      candidate=candidate, paired_modules=paired_modules,
                      records=records, input_sha256=inputs, sizes=sizes,
                      source_bytes=sum(s["source_bytes"] for s in sizes),
                      olean_bytes=sum(s["olean_bytes"] for s in sizes),
                      sampled_peak_tree_rss_bytes=max(r["sampled_peak_tree_rss_bytes"] for r in records),
                      python=platform.python_version(), psutil=psutil.__version__,
                      platform=platform.platform(), logical_cpus=os.cpu_count(),
                      proof_processes=1, lean_threads=1,
                      max_sampled_processes=max(r.get("sampled_peak_process_count", 1) for r in records),
                      lean=subprocess.check_output([lean, "--version"], text=True).strip())
        (out / "results.json").write_text(json.dumps(result, indent=2), encoding="utf-8")
        print(f"Passed: {out}", flush=True)
    except BaseException as exc:
        (out / "failure.json").write_text(json.dumps(dict(
            status="failed", error=str(exc), wall_s=time.perf_counter()-start,
            records=records, input_sha256=inputs), indent=2), encoding="utf-8")
        raise


if __name__ == "__main__":
    main()
