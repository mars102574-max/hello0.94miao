import Buthe.StageTwo.BracketChunks
import Buthe.StageTwo.ZetaWindow
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Buthe.StageTwo.WindowCertificate

/-- Riemann–Siegel phase with the continuous argument of Gamma starting at
    zero. Along `1/4 + it/2` that argument has derivative `Re (Γ'/Γ) / 2`. -/
noncomputable def riemannSiegelTheta (t : ℝ) : ℝ :=
  (∫ u in 0..t, (logDeriv Complex.Gamma (1 / 4 + (u : ℂ) * Complex.I / 2)).re / 2) -
    t / 2 * Real.log Real.pi

def Boundary.encloses (b : Boundary) (t : ℝ) : Prop :=
  (ZetaWindow.q80 b.lo : ℝ) ≤ t ∧ t ≤ (ZetaWindow.q80 b.hi : ℝ)

def Boundary.gramRoot (b : Boundary) (index : Nat) (t : ℝ) : Prop :=
  b.encloses t ∧ 7 ≤ t ∧ riemannSiegelTheta t = (index : ℝ) * Real.pi

/-- A fixed endpoint must match its key. A Gram endpoint must enclose a
    unique solution of the indexed phase equation. -/
def Boundary.HasExactHeight (b : Boundary) : Prop :=
  match b.key with
  | .fixed q => b.encloses (ZetaWindow.q80 q : ℝ)
  | .gram index => ∃! t, b.gramRoot index t

/-- Use the same exact height whenever both neighboring slices use the
    same boundary record. A slice certificate proves that this value is valid. -/
noncomputable def Boundary.height (b : Boundary) : ℝ := by
  classical
  exact match b.key with
  | .fixed q => (ZetaWindow.q80 q : ℝ)
  | .gram index =>
    if h : ∃ t, b.gramRoot index t then Classical.choose h else 0

theorem Boundary.encloses_height {b : Boundary} (h : b.HasExactHeight) : b.encloses b.height := by
  cases key : b.key with
  | fixed q =>
    simpa only [Boundary.HasExactHeight, key, Boundary.height] using h
  | gram index =>
    have unique : ∃! t, b.gramRoot index t := by simpa only [Boundary.HasExactHeight, key] using h
    have someRoot := unique.exists
    simpa only [Boundary.height, key, dite_eq_left someRoot] using (Classical.choose_spec someRoot).1

theorem Boundary.theta_height {b : Boundary} {index : Nat} (key : b.key = .gram index)
    (h : b.HasExactHeight) : riemannSiegelTheta b.height = (index : ℝ) * Real.pi := by
  have unique : ∃! t, b.gramRoot index t := by simpa only [Boundary.HasExactHeight, key] using h
  have someRoot := unique.exists
  simpa only [Boundary.height, key, dite_eq_left someRoot] using (Classical.choose_spec someRoot).2.2

/-- The release goal binds the frozen slice and its exact table to the
    classical ζ zero set, including multiplicities and all of the strip. -/
def CertifiedSlot (s : Slot) : Prop :=
  ∃ t, s.data = some t ∧ t.window = s.window ∧
    s.window.left.HasExactHeight ∧ s.window.right.HasExactHeight ∧
    ZetaWindow.Certified s.window.left.height s.window.right.height
      (t.boxes.map ZetaWindow.simpleBox)

theorem no_certificate_without_table {s : Slot} (absent : s.data = none) : ¬ CertifiedSlot s := by
  rintro ⟨t, present, _⟩
  rw [absent] at present
  cases present

theorem certify_slot {w : Window} {t : Table}
    (checked : inspect w (some t) = .awaitingAnalyticEvidence)
    (left : w.left.HasExactHeight) (right : w.right.HasExactHeight)
    (zeros : ∀ b ∈ t.boxes, ZetaWindow.HasZero b)
    (upper : ZetaWindow.count w.left.height w.right.height ≤ t.boxes.length) :
    CertifiedSlot ⟨w, some t⟩ := by
  obtain ⟨table, eq, input⟩ := inspected_input checked
  cases eq
  have fmt := input.formatOK
  simp only [Window.formatOK, Bool.and_eq_true, decide_eq_true_eq] at fmt
  have endpoints : w.left.hi < w.right.lo := by tauto
  have inner : (ZetaWindow.q80 w.left.hi : ℝ) ≤ (ZetaWindow.q80 w.right.lo : ℝ) :=
    by exact_mod_cast (ZetaWindow.q80_mono endpoints).le
  have lower := (Boundary.encloses_height left).2
  have higher := (Boundary.encloses_height right).1
  refine ⟨t, rfl, input.windowMatch, left, right, ?_⟩
  exact ZetaWindow.certified (lower.trans (inner.trans higher)) lower higher input.geometry zeros upper

end Buthe.StageTwo.WindowCertificate
