"""Compare the same frozen eight-row certificate with exact and interval EM tails.

Run after `lake build PackedW000001R00000769`. Only the tail option differs;
both runs compile from source with lean -j1 and then replay with leanchecker.
Uses the Python standard library. Generated files stay under .lake/.
"""

import argparse
import datetime as dt
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time


ROOT = Path(__file__).resolve().parents[1]
SAMPLE = "PackedW000001R00000769"


def run(command, log, env):
    start = time.perf_counter()
    proc = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    elapsed = time.perf_counter() - start
    log.write_text(proc.stdout, encoding="utf-8")
    if proc.returncode:
        raise RuntimeError(f"{command} failed ({proc.returncode}); see {log}")
    return elapsed, proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    source = (ROOT / f"{SAMPLE}.lean").read_text(encoding="utf-8")
    out = ROOT / ".lake" / "em-tail-benchmark" / dt.datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(out) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    version = subprocess.check_output([args.lake, "env", "lean", "--version"],
                                      cwd=ROOT, env=env, text=True).strip()
    records = []
    for rep in range(args.repeats):
        # Alternate order to reduce systematic warm-cache bias.
        modes = [False, True] if rep % 2 == 0 else [True, False]
        for fixed in modes:
            mode = "fixed" if fixed else "exact"
            module = f"Stage2TailBench{mode.capitalize()}{rep}"
            text = source.replace(SAMPLE, module)
            options = f"set_option hello094.fixedEMTail {str(fixed).lower()}\n"
            text = text.replace(f"namespace {module}", options + f"namespace {module}", 1)
            src = out / f"{module}.lean"
            obj = out / f"{module}.olean"
            src.write_text(text, encoding="utf-8")
            compile_s, log = run([args.lake, "env", "lean", "-j1", f"--root={out}",
                                  "-o", str(obj), str(src)], out / f"{module}-compile.log", env)
            if "sorryAx" in log or "Lean.ofReduceBool" in log:
                raise RuntimeError(f"unexpected trusted axiom; see {module}-compile.log")
            replay_s, _ = run([args.lake, "env", "leanchecker", "-v", module],
                               out / f"{module}-replay.log", env)
            record = dict(mode=mode, repeat=rep+1, rows=8, compile_s=compile_s,
                          replay_s=replay_s, total_s=compile_s+replay_s,
                          seconds_per_zero=(compile_s+replay_s)/8,
                          olean_bytes=obj.stat().st_size)
            records.append(record)
            print(json.dumps(record), flush=True)
            (out / "partial.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
    medians = {mode: statistics.median(r["total_s"] for r in records if r["mode"] == mode)
               for mode in ["exact", "fixed"]}
    result = dict(lean=version, platform=platform.platform(),
                  processor=platform.processor(), logical_cpus=os.cpu_count(),
                  proof_workers=1, sample=SAMPLE, rows=8,
                  scope="warm shared coefficients; page compilation plus module kernel replay",
                  records=records, median_total_s=medians,
                  speedup=medians["exact"] / medians["fixed"])
    target = out / "results.json"
    target.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"Results: {target}", flush=True)


if __name__ == "__main__":
    main()
