module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace Buthe

/-- Büthe's bound on a left-open, right-closed interval with integer endpoints. -/
def PsiBoundOn (lo hi : ℕ) : Prop :=
  ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
    |Chebyshev.psi x - x| ≤ (47 / 50 : ℝ) * Real.sqrt x

/-- Positive-ordinate zeros of ζ in the open critical strip, owned by (lo, hi]. -/
def IsZeroInBand (lo hi : ℕ) (z : ℂ) : Prop :=
  0 < z.re ∧ z.re < 1 ∧ (lo : ℝ) < z.im ∧ z.im ≤ (hi : ℝ) ∧ riemannZeta z = 0

/-- The finite-height RH obligation needed by the conditional middle-tail estimate. -/
def CriticalLineOn (lo hi : ℕ) : Prop :=
  ∀ z : ℂ, IsZeroInBand lo hi z → z.re = (1 / 2 : ℝ)

/-- Rational isolation bounds with the order of vanishing, counting multiplicity. -/
structure ZeroBox where
  lower : ℚ
  upper : ℚ
  multiplicity : ℕ

def ZeroBox.contains (b : ZeroBox) (z : ℂ) : Prop :=
  (b.lower : ℝ) ≤ z.im ∧ z.im ≤ (b.upper : ℝ)

/-- Check the submitted list against the mathematical zeros, independently of its producer. -/
def ValidZeroList (lo hi : ℕ) (boxes : List ZeroBox) : Prop :=
  CriticalLineOn lo hi ∧
  boxes.Pairwise (fun a b => a.upper < b.lower) ∧
  (∀ b ∈ boxes, b.lower ≤ b.upper ∧ b.upper - b.lower ≤ (1 / 2 ^ 64 : ℚ) ∧
    0 < b.multiplicity ∧
    (∃! z : ℂ, IsZeroInBand lo hi z ∧ b.contains z) ∧
    (∀ z : ℂ, IsZeroInBand lo hi z → b.contains z →
      analyticOrderAt riemannZeta z = b.multiplicity)) ∧
  (∀ z : ℂ, IsZeroInBand lo hi z → ∃ b ∈ boxes, b.contains z)

/-- For an explicit sum the solver supplies the boxes themselves and a proof of validity. -/
def IsolateZerosOn (lo hi : ℕ) : Prop :=
  ∃ boxes : List ZeroBox, ValidZeroList lo hi boxes

/-- Concrete first-stage evidence for one slice. The explicit sum uses certified
    ordinates up to sumHeight; the remaining band only needs the critical-line fact.
    The analytic proof must use the very same boxes and justify its cutoffs. -/
structure SliceZeroEvidence (sumHeight tailHeight : ℕ) where
  boxes : List ZeroBox
  valid : ValidZeroList 0 sumHeight boxes
  orderedHeights : sumHeight ≤ tailHeight
  tailOnLine : CriticalLineOn sumHeight tailHeight

end Buthe
