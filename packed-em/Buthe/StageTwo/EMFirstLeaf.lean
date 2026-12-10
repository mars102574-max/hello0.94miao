import Init

namespace Buthe.StageTwo.EMLeaf

/-- Signed fixed-point bounds in units of 2^(-192). All divisions by
    positive integers round outwards. -/
structure Box where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def unit : Int := 2^192

/-- Ascending indices 0 through count-1, using structural recursion. -/
def foldSteps {α : Type} (count : Nat) (initial : α) (step : Nat → α → α) : α :=
  loop count 0 initial
where
  loop : Nat → Nat → α → α
    | 0, _, acc => acc
    | n+1, i, acc => loop n (i+1) (step i acc)

private def ceiling (a d : Int) : Int := -((-a) / d)

namespace Box

def integer (n : Int) : Box := ⟨n*unit, n*unit⟩

def fraction (a : Int) (d : Nat) : Box :=
  ⟨(a*unit) / d, ceiling (a*unit) d⟩

def plus (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩
def minus (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def widen (a : Box) (quanta : Nat) : Box := ⟨a.lo-quanta, a.hi+quanta⟩
def divNat (a : Box) (d : Nat) : Box := ⟨a.lo/d, ceiling a.hi d⟩

def times (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh) / unit, ceiling (max (max ll lh) (max hl hh)) unit⟩

def reciprocalPositive (a : Box) : Option Box :=
  if 0 < a.lo && a.lo ≤ a.hi then
    some ⟨unit^2/a.hi, ceiling (unit^2) a.lo⟩
  else none

end Box

structure ComplexBox where
  re : Box
  im : Box
  deriving Repr, DecidableEq

namespace ComplexBox

def scalar (a : Box) : ComplexBox := ⟨a, .integer 0⟩
def plus (a b : ComplexBox) : ComplexBox := ⟨a.re.plus b.re, a.im.plus b.im⟩
def scale (z : ComplexBox) (a : Box) : ComplexBox := ⟨z.re.times a, z.im.times a⟩
def divNat (z : ComplexBox) (d : Nat) : ComplexBox := ⟨z.re.divNat d, z.im.divNat d⟩

def times (a b : ComplexBox) : ComplexBox :=
  ⟨(a.re.times b.re).plus (a.im.times b.im).minus,
   (a.re.times b.im).plus (a.im.times b.re)⟩

end ComplexBox

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

private def choose (n k : Nat) : Nat := factorial n / (factorial k * factorial (n-k))

/-- 2 atanh(u) up through u^159/159. All calls use 0 ≤ u ≤ 1/3. -/
def logMantissa (u : Box) : Box :=
  let square := u.times u
  let result := foldSteps 80 (u, Box.integer 0) fun j (power,total) =>
    (power.times square, total.plus (power.divNat (2*j+1)))
  ((Box.integer 2).times result.2).widen 1

def logInteger (logTwo : Box) (n : Nat) : Box :=
  let e := n.log2
  let d := 2^e
  let u := Box.fraction (Int.ofNat (n-d)) (n+d)
  ((Box.integer e).times logTwo).plus (logMantissa u)

/-- For |a| ≤ 1/2 the absolute exponential tail after degree 50 is
    at most 2/(2^51 * 51!), less than one working quantum. -/
def exponentialPhase (angle : Box) : Option ComplexBox := do
  let a := angle.divNat 128
  if !(a.lo ≥ -(unit/2) && a.hi ≤ unit/2) then none else
    let arg : ComplexBox := ⟨.integer 0, a⟩
    let one := ComplexBox.scalar (.integer 1)
    let (_,total) := foldSteps 50 (one,one) fun k (term,total) =>
      let next := (term.times arg).divNat (k+1)
      (next,total.plus next)
    let base : ComplexBox := ⟨total.re.widen 1,total.im.widen 1⟩
    some (foldSteps 7 base fun _ v => v.times v)

def logTwoBox : Box := logMantissa (.fraction 1 3)

/-- The precomputed logarithm is shared by the value and its complex
    derivative. The amplitude is checked using the two exact integer squares. -/
def powerTermAtLog (t logN : Box) (n : Nat) : Option ComplexBox := do
  if n == 0 then none else pure ()
  let q := Nat.sqrt ((2^384)/n)
  if !(n*q^2 ≤ 2^384 && 2^384 < n*(q+1)^2) then none else pure ()
  let amplitude : Box := ⟨q, (q:Int)+1⟩
  let angle := (t.times logN).minus
  return (← exponentialPhase angle).scale amplitude

private def powerTerm (logTwo t : Box) (n : Nat) : Option ComplexBox :=
  powerTermAtLog t (logInteger logTwo n) n

/-- B_0,...,B_32 over one common denominator. Verify all coefficients
    by the triangular recurrence before using them for any correction. -/
def bernDen : Nat := 200560490130
def bernNum : Array Int := #[
  200560490130,-100280245065,33426748355,0,-6685349671,0,4775249765,0,
  -6685349671,0,15193976525,0,-50764578271,0,233987238485,0,
  -1422406456471,0,11025046391645,0,-106121417400271,0,1241895261612005,0,
  -17364578000033671,0,285902421635395565,0,-5474946602643188671,0,
  120653354922346558325,0,-3031735699207849905271]

def bernoulliRowsOK : Bool :=
  bernNum.size == 33 && decide (bernNum.getD 0 0 = Int.ofNat bernDen) &&
  foldSteps 32 true fun i ok =>
    let r := i+1
    let row := foldSteps (r+1) (0 : Int) fun j acc =>
      acc + Int.ofNat (choose (r+1) j) * bernNum.getD j 0
    ok && decide (row = 0)

def correctionStep (t : Box) (j : Nat) (state : ComplexBox × ComplexBox) : ComplexBox × ComplexBox :=
  let rising := state.2.times ⟨(Box.fraction 1 2).plus (.integer j),t⟩
  let k := j+1
  if k%2 == 1 then
    let c := Box.fraction (bernNum.getD (k+1) 0) (bernDen*factorial (k+1))
    (state.1.plus ((rising.divNat (64^k)).scale c),rising)
  else (state.1,rising)

/-- Rational correction factor multiplying 64^(-s) in the EM formula. -/
def correctionFactor (t : Box) : Option ComplexBox := do
  let half := Box.fraction 1 2
  let inverseNorm ← ((half.times half).plus (t.times t)).reciprocalPositive
  let inverseSMinusOne := (ComplexBox.mk half.minus t.minus).scale inverseNorm
  let first := (inverseSMinusOne.scale (.integer 64)).plus (.scalar half)
  return (foldSteps 31 (first,ComplexBox.scalar (.integer 1)) (correctionStep t)).1

/-- The interval contains the finite EM formula evaluated with the indicated
    series truncations and explicit numerical margins. Its identification
    with classical zeta requires the analytic EM identity and its remainder. -/
def em32 (q80 : Nat) : Option ComplexBox := do
  if q80 > 15*2^80 then none else pure ()
  let t := Box.fraction q80 (2^80)
  let logTwo := logTwoBox
  let head ← foldSteps 63 (some (ComplexBox.scalar (.integer 0))) fun k acc => do
    let z ← acc
    return z.plus (← powerTerm logTwo t (k+1))
  let a ← powerTerm logTwo t 64
  let bracket ← correctionFactor t
  return head.plus (a.times bracket)

/-- Integer numerator obtained by bounding |B_32(u)| coefficientwise
    for 0 ≤ u ≤ 1. The remaining product bounds |(1/2+it)_32|
    for t ≤ 15; the integral majorant is at most 64^(-31). -/
def remainderBudgetOK : Bool :=
  let polynomial := foldSteps 33 0 fun k acc => acc + choose 32 k * (bernNum.getD k 0).natAbs
  let rising := foldSteps 32 1 fun k acc => acc*(31+2*k)
  decide (polynomial*rising*2^105 < bernDen*factorial 32*2^32*64^31)

/-- Finite arithmetic alone. The bounds below concern the computed
    rectangle plus a 2^(-105) margin in each coordinate. -/
def padded (q80 : Nat) : Option ComplexBox := do
  let value ← em32 q80
  return ⟨value.re.widen (2^87), value.im.widen (2^87)⟩

def firstLeft : Nat := 17087834176999120219905779
def firstRight : Nat := 17087834176999120219905780

def quadrants (l r : ComplexBox) : Bool :=
  decide (0 < l.re.lo ∧ l.im.hi < 0 ∧ r.re.hi < 0 ∧ 0 < r.im.lo)

def boxQuadrants (l r : Option ComplexBox) : Bool :=
  match l with
  | none => false
  | some a => match r with
    | none => false
    | some b => quadrants a b

def oppositeEndpointQuadrants (lo hi : Nat) : Bool :=
  boxQuadrants (padded lo) (padded hi)

end Buthe.StageTwo.EMLeaf
