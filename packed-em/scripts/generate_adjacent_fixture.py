"""Generate local Turing bounds without importing earlier zero pages.

mpmath proposes phase bounds only. Lean checks every phase and Hardy sign.
The generated witness intervals are buffer data, not exported Q80 boxes.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import tempfile

import mpmath as mp

ROOT = Path(__file__).resolve().parents[1]


def coordinates():
    text = (ROOT / "PackedTable/W000001/P0000.lean").read_text(encoding="utf-8")
    rows, previous = [], 0
    for count, packed in re.findall(r"⟨(\d+), 0x([0-9a-f]+)⟩", text):
        word = int(packed, 16)
        for _ in range(int(count)):
            digit = word % (1 << 100)
            lo = previous + (digit >> 16) + 1
            hi = lo + (digit & 65535) + 1
            rows.append((lo, hi))
            previous, word = hi, word >> 100
    return rows


def real(n, d=1000):
    return f"(({n}:ℝ)/{d})"


def generate_bound(height, lower, rows):
    mp.mp.dps = 45
    count = sum(hi < height*(1 << 80) for _, hi in rows)
    left, right = (height-32, height) if lower else (height+Fraction(1,2), height+Fraction(65,2))
    roots = [round(Fraction(lo+hi, 2*(1 << 80))*1000) for lo, hi in rows
             if left*(1 << 80) < lo and hi < right*(1 << 80)]
    ranges = [(x-50, x+50) for x in roots]
    assert all(a[1] < b[0] for a, b in zip(ranges, ranges[1:]))
    points = sorted(set([int(left*1000), int(right*1000), *range(int(left*1000), int(right*1000)+1, 1000),
                         *(x for pair in ranges for x in pair)]))
    name = f"Adjacent{'Lower' if lower else 'Upper'}{height}"
    lines = ["import Buthe.StageTwo.WindowTuring", f"namespace {name}",
             "open Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.WindowTuring",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 65536"]
    for j, (a, b) in enumerate(ranges):
        lines += [f"private theorem g{j} : riemannZeta.N {real(a)} + 1 ≤ riemannZeta.N {real(b)} :=",
                  f"  ZetaWindow.prefix_gain (by norm_num) (by count_rs {a} {b})"]
    # Prefix runs for upper bounds; suffix runs for lower bounds.
    indices = list(reversed(range(len(ranges)))) if lower else list(range(len(ranges)))
    for position, j in enumerate(indices):
        a, b = (ranges[j][0], ranges[-1][1]) if lower else (ranges[0][0], ranges[j][1])
        lines += [f"private theorem run{j} : riemannZeta.N {real(a)} + {position+1} ≤ riemannZeta.N {real(b)} := by"]
        if position == 0:
            lines += [f"  exact g{j}"]
        else:
            first, second = (f"g{j}", f"run{j+1}") if lower else (f"run{j-1}", f"g{j}")
            m, n = (1, position) if lower else (position, 1)
            lines += [f"  exact ZetaWindow.prefix_gain_append (m:={m}) (n:={n}) {first} {second} (by norm_num)"]
    bad = f"riemannZeta.N {real(right*1000)} ≤ ({count}:ℝ)-1" if lower else f"({count}:ℝ)+1 ≤ riemannZeta.N {real(left*1000)}"
    costs = []
    for i, (a, b) in enumerate(zip(points, points[1:])):
        boundary = a if lower else b
        theta = mp.siegeltheta(mp.mpf(boundary)/1000)/mp.pi*1024
        u = int(mp.floor(theta))-2 if lower else int(mp.ceil(theta))+2
        found = [j for j, (ra, rb) in enumerate(ranges) if (b <= ra if lower else rb <= a)]
        gained = len(found)
        v = count-1-gained if lower else count+1+gained
        cost = Fraction(b-a, 1000)*(v-1-Fraction(u, 1024))
        costs.append(cost)
        relation = f"area {real(a)} {real(b)} ≤ {real(cost.numerator,cost.denominator)}" if lower else f"{real(cost.numerator,cost.denominator)} ≤ area {real(a)} {real(b)}"
        lines += [f"private theorem cell{i} (bad : {bad}) : {relation} := by"]
        terms = ["bad"]
        if gained:
            j = found[0] if lower else found[-1]
            terms += [f"run{j}",
                      f"riemannZeta.N_mono (show {real(b if lower else left*1000)} ≤ {real(ranges[j][0] if lower else ranges[0][0])} by norm_num)",
                      f"riemannZeta.N_mono (show {real(ranges[-1][1] if lower else ranges[j][1])} ≤ {real(right*1000 if lower else a)} by norm_num)"]
        else:
            terms += [f"riemannZeta.N_mono (show {real(b if lower else left*1000)} ≤ {real(right*1000 if lower else a)} by norm_num)"]
        hn = f"riemannZeta.N {real(b)} ≤ ({v}:ℝ)" if lower else f"({v}:ℝ) ≤ riemannZeta.N {real(a)}"
        phase = f"{real(u,1024)} * Real.pi ≤ riemannSiegelTheta {real(a)}" if lower else f"riemannSiegelTheta {real(b)} ≤ {real(u,1024)} * Real.pi"
        lines += [f"  have hn : {hn} := by linarith only [{', '.join(terms)}]",
                  f"  have hp : {phase} := phase_{'low' if lower else 'high'} (by norm_num) (by phase_margin)",
                  f"  have hc := cell_{'upper' if lower else 'lower'} (a:={real(a)}) (b:={real(b)}) (v:={v}) (u:={u}) (d:=1024) (by decide) (by norm_num) (by norm_num) (by norm_num at hn ⊢; exact hn) (by norm_num at hp ⊢; exact hp)",
                  "  norm_num at hc ⊢", "  exact hc"]
    total = sum(costs)
    assert total < -10 if lower else total > 10, total
    # A balanced integral tree keeps elaboration and proof replay shallow.
    layer = [(f"cell{i}", points[i], points[i+1], cost) for i, cost in enumerate(costs)]
    depth = 0
    while len(layer)>1:
        next_layer=[]
        for i in range(0,len(layer),2):
            if i+1==len(layer):
                next_layer.append(layer[i]); continue
            x,a,b,p=layer[i]; y,_,c,q=layer[i+1]
            term=f"area{depth}_{i//2}"; value=p+q
            relation=f"area {real(a)} {real(c)} ≤ {real(value.numerator,value.denominator)}" if lower else f"{real(value.numerator,value.denominator)} ≤ area {real(a)} {real(c)}"
            lines += [f"private theorem {term} (bad : {bad}) : {relation} := by",
                      f"  have h := area_{'upper' if lower else 'lower'}_join (by norm_num : 0 < {real(a)}) (by norm_num : {real(a)} ≤ {real(b)}) (by norm_num : {real(b)} ≤ {real(c)}) ({x} bad) ({y} bad)",
                      "  norm_num at h ⊢","  exact h"]
            next_layer.append((term,a,c,value))
        layer=next_layer; depth+=1
    statement=f"({count}:ℝ) ≤ riemannZeta.N {height}" if lower else f"riemannZeta.N {real(int(left*1000))} ≤ ({count}:ℝ)"
    lines += [f"theorem bound : {statement} := by",
              f"  have h := {'lower' if lower else 'upper'}_prefix (a:={real(int(left*1000))}) (b:={real(int(right*1000))}) (K:={count}) (cost:=10)",
              "    (by linarith [Real.pi_lt_four]) (by norm_num) (by exact log_budget (by norm_num) (by norm_num))",
              f"    (by intro bad; have h := {layer[0][0]} bad; linarith only [h])",
              "  norm_num at h ⊢", "  exact h",
              "#print axioms bound",f"end {name}"]
    (ROOT/f"{name}.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
    print(name,count,"cells",len(costs),"area bound",float(total))


def generate_page(rows):
    selected=[(lo,hi) for lo,hi in rows if 1184*(1 << 80)<lo and hi<1194*(1 << 80)]
    assert len(selected)==9
    lines=["import PackedC1470053796651389076442710016N515",
           "import PackedTable.W000001.P0000",
           "namespace AdjacentRows801",
           "open Buthe.StageTwo Buthe.StageTwo.ZetaWindow",
           "set_option maxHeartbeats 0","set_option maxRecDepth 65536",
           "set_option exponentiation.threshold 2048",
           "def boxes := (PackedTable.W000001.P0000.boxes.drop 800).take 9",
           "theorem found : ∀ b ∈ boxes, HasZero b := by",
           "  q80_packed_pairs boxes => ["]
    lines += [f"    ({lo},{hi},1470053796651389076442710016,48,515){',' if i<8 else ']'}" for i,(lo,hi) in enumerate(selected)]
    lines += ["#print axioms found","end AdjacentRows801"]
    (ROOT/"AdjacentRows801.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")


def generate(rows):
    generate_bound(1175,True,rows)
    generate_bound(1184,False,rows)
    generate_bound(1184,True,rows)
    generate_bound(1194,False,rows)
    generate_page(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="regenerate in a temporary directory and compare exact bytes")
    args = parser.parse_args()
    rows = coordinates()
    if args.check:
        original = ROOT
        with tempfile.TemporaryDirectory(prefix="adjacent-fixture-") as temporary:
            ROOT = Path(temporary)
            generate(rows)
            files = {}
            for generated in sorted(ROOT.glob("*.lean")):
                content = generated.read_bytes()
                if content != (original / generated.name).read_bytes():
                    raise SystemExit(f"Generated source differs: {generated.name}")
                files[generated.name] = hashlib.sha256(content).hexdigest()
            print(json.dumps(dict(status="passed", generated_sha256=files,
                                  mpmath=mp.__version__), indent=2))
    else:
        generate(rows)
