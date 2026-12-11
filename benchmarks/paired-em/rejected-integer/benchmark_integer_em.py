"""Compare exact rational and integer Horner tails on a frozen proof page.

Build the page first. Each trial recompiles source with lean -j1 and runs
leanchecker independently. Shared coefficients are warm and excluded, so this
is a page microbenchmark, not the two-window acceptance throughput.
Requires psutil for process-tree working-set and CPU sampling.
"""

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time

import psutil

ROOT = Path(__file__).resolve().parents[3] / "packed-em"


def measure(command, log, env):
    start = time.perf_counter()
    peak = 0
    cpu = {}
    with log.open("w", encoding="utf-8") as stream:
        proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=stream,
                                stderr=subprocess.STDOUT)
        parent = psutil.Process(proc.pid)
        while True:
            processes = [parent]
            try:
                processes += parent.children(recursive=True)
            except psutil.Error:
                pass
            working_set = 0
            for p in processes:
                try:
                    working_set += p.memory_info().rss
                    t = p.cpu_times()
                    cpu[(p.pid, p.create_time())] = t.user + t.system
                except psutil.Error:
                    pass
            peak = max(peak, working_set)
            if proc.poll() is not None:
                break
            time.sleep(0.05)
    elapsed = time.perf_counter() - start
    if proc.returncode:
        raise RuntimeError(f"Command failed ({proc.returncode}); see {log}")
    output = log.read_text(encoding="utf-8", errors="replace")
    if "sorryAx" in output or "Lean.ofReduceBool" in output:
        raise RuntimeError(f"Unexpected proof axiom; see {log}")
    return dict(wall_s=elapsed, sampled_peak_tree_rss_bytes=peak,
                sampled_cpu_s=sum(cpu.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--sample", default="PackedW000001R00000769")
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    source = (ROOT / f"{args.sample}.lean").read_text(encoding="utf-8")
    out = ROOT / ".lake" / "integer-em-benchmark" / dt.datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(out) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    version = subprocess.check_output([args.lake, "env", "lean", "--version"],
                                      cwd=ROOT, env=env, text=True).strip()
    records = []
    for rep in range(args.repeats):
        modes = [False, True] if rep % 2 == 0 else [True, False]
        for integer in modes:
            mode = "integer" if integer else "reference"
            module = f"EMIntegerBench{mode.capitalize()}{rep}"
            text = source.replace(args.sample, module)
            text = text.replace(f"namespace {module}",
                                f"set_option hello094.integerEMTail {str(integer).lower()}\nnamespace {module}", 1)
            src, obj = out / f"{module}.lean", out / f"{module}.olean"
            src.write_text(text, encoding="utf-8")
            compile_run = measure([args.lake, "env", "lean", "-j1", f"--root={out}",
                                   "-o", str(obj), str(src)], out / f"{module}-compile.log", env)
            replay_run = measure([args.lake, "env", "leanchecker", "-v", module],
                                 out / f"{module}-replay.log", env)
            total = compile_run["wall_s"] + replay_run["wall_s"]
            record = dict(mode=mode, repeat=rep+1, rows=8, compile=compile_run,
                          replay=replay_run, total_s=total, seconds_per_zero=total/8,
                          source_bytes=src.stat().st_size, olean_bytes=obj.stat().st_size,
                          olean_sha256=hashlib.sha256(obj.read_bytes()).hexdigest())
            records.append(record)
            print(json.dumps(record), flush=True)
            (out / "partial.json").write_text(json.dumps(records, indent=2), encoding="utf-8")
    medians = {mode: statistics.median(r["total_s"] for r in records if r["mode"] == mode)
               for mode in ["reference", "integer"]}
    result = dict(lean=version, platform=platform.platform(), processor=platform.processor(),
                  logical_cpus=os.cpu_count(), proof_processes=1, lean_threads=1,
                  memory_sampling_interval_s=0.05, sample=args.sample, rows=8,
                  scope="warm shared coefficients; page source compilation plus independent module kernel replay",
                  records=records, median_total_s=medians,
                  speedup=medians["reference"]/medians["integer"])
    target = out / "results.json"
    target.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"Results: {target}", flush=True)


if __name__ == "__main__":
    main()
