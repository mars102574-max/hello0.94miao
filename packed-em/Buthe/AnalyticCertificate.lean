module

public import Buthe.Spec

@[expose] public section

namespace Buthe

/-- Rational smoothing parameters and the two cutoffs used by a slice. -/
structure AnalyticParameters where
  c : ℚ
  epsilon : ℚ
  sumHeight : ℕ
  tailHeight : ℕ

noncomputable section

/-- sinh(sqrt u)/sqrt u, with its removable value at zero and real continuation. -/
def loganFactor (u : ℝ) : ℝ :=
  if u = 0 then 1 else if 0 < u then Real.sinh (Real.sqrt u) / Real.sqrt u
  else Real.sin (Real.sqrt (-u)) / Real.sqrt (-u)

/-- The normalized finite term in the smoothed explicit formula, evaluated at the actual
    zero of each certified box. The common c/sinh(c) cancels in the ratio. -/
def finiteZeroTerm (p : AnalyticParameters) (e : SliceZeroEvidence p.sumHeight p.tailHeight)
    (x : ℝ) : ℝ :=
  let c : ℝ := p.c
  let eps : ℝ := p.epsilon
  let norm := loganFactor (c^2 + (eps/2)^2)
  (e.boxes.attach.map fun b =>
    let z := Classical.choose (e.valid.2.2.1 b.val b.property).2.2.2.1.exists
    let weight := loganFactor (c^2 - (eps * z.im)^2) / norm
    2 * (b.val.multiplicity : ℝ) * weight *
      ((Complex.exp (Complex.I * (z.im * Real.log x)) / z).re)).sum

/-- All bounds use the same certified zeros, nodes and budgets. The combined
    residual covers smoothing, the omitted zeros and any explicit-formula error.
    A slice may prove the interpolation estimate using any rigorous algorithm. -/
structure AnalyticCertificate (lo hi : ℕ) (expected : Option AnalyticParameters) where
  params : AnalyticParameters
  matchesPlan : ∀ p, expected = some p → params = p
  c_pos : 0 < params.c
  epsilon_pos : 0 < params.epsilon
  zeros : SliceZeroEvidence params.sumHeight params.tailHeight
  hasZeros : zeros.boxes ≠ []
  count : ℕ
  node : Fin count → ℝ
  anchor : ℝ → Fin count
  tailError : ℝ → ℝ
  interpolationError : ℝ → ℝ
  /-- Use unnormalized values so that no division at an endpoint is needed. -/
  explicitRemainder : ∀ x : ℝ, lo < x → x ≤ hi →
    |(x - Chebyshev.psi x) - Real.sqrt x * finiteZeroTerm params zeros x| ≤ tailError x
  interpolate : ∀ x : ℝ, lo < x → x ≤ hi →
    |Real.sqrt x * (finiteZeroTerm params zeros x -
      finiteZeroTerm params zeros (node (anchor x)))| ≤ interpolationError x
  sampleBudget : ∀ x : ℝ, lo < x → x ≤ hi →
    tailError x + interpolationError x +
      |Real.sqrt x * finiteZeroTerm params zeros (node (anchor x))| ≤ 47 / 50 * Real.sqrt x

theorem AnalyticCertificate.bound {lo hi expected} (cert : AnalyticCertificate lo hi expected) :
    PsiBoundOn lo hi := by
  intro x hlo hhi
  let a := Real.sqrt x * finiteZeroTerm cert.params cert.zeros x
  let b := Real.sqrt x * finiteZeroTerm cert.params cert.zeros (cert.node (cert.anchor x))
  have h₁ : |(x - Chebyshev.psi x) - a| ≤ cert.tailError x := cert.explicitRemainder x hlo hhi
  have h₂ : |a - b| ≤ cert.interpolationError x := by
    simpa [a, b, mul_sub] using cert.interpolate x hlo hhi
  have h₃ := cert.sampleBudget x hlo hhi
  rw [abs_sub_comm]
  calc
    |x - Chebyshev.psi x| = |((x - Chebyshev.psi x) - a) + (a - b) + b| := by congr 1; ring
    _ ≤ (|(x - Chebyshev.psi x) - a| + |a - b|) + |b| :=
      le_trans (abs_add_le ..) (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := le_trans (add_le_add_left (add_le_add h₁ h₂) _) h₃

end
end Buthe
