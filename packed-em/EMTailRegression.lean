import Buthe.StageTwo.EMTail

open Native Buthe.StageTwo.HighEndpoint.EMTail

/-! Numerical cross-checks supplement `fixedChecked`, whose proof covers every
positive height/denominator and every supported expansion order. No native
evaluation is used to discharge a proof obligation. -/

private def containsRat (e : Encl) (r : ℚ) : Bool :=
  let c := (if e.neg then -(e.cn : ℚ) else e.cn) / e.cd
  decide (|r-c| ≤ (e.rn : ℚ)/e.rd)

#eval do
  let den := 2^80
  let points := [14*den+1, 1386126315734175766606952821,
    1386126315734175766606952822, 1395943645211291430208777728,
    100000000000*den+1]
  let mut count := 0
  for tn in points do
    for n in [1, 467, 515, 40000000000] do
      for m in [0, 1, 12, 48] do
        let exact := value tn den n m
        -- Include deliberately coarse grids: they must widen, never lie.
        for w in [1, 1024*10^70] do
          let (x,y) := fixedProjected tn den n m w
          unless containsRat x exact.1 && containsRat y exact.2 do
            throw <| IO.userError s!"tail enclosure failed at {tn}/{den}, N={n}, M={m}, W={w}"
          count := count+1
  IO.println s!"{count} fixed-point EM enclosures contain the exact rational result"

#print axioms fixedChecked
