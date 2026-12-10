module

public import Native.RiemannSiegel

@[expose] public section

namespace BSN

open Complex Enclosure Native

/-- Evaluate the Dirichlet head of Euler–Maclaurin using one integer grid.
    Returned enclosures cover the real part and the signed imaginary part. -/
def dirichletHead (tn td W ν : ℕ) : Option (Encl × Encl) :=
  let tab := termTable ν W
  tab.H.bind fun H =>
    let phases := anglesAux tab H (Fx.ofRat false tn td tab.Q) W (ν + 1) #[]
    (sumTerms tab phases ν).map fun S => (Fx.toEncl tab.Q S.1, Fx.toEncl tab.Q S.2.neg)

theorem dirichletHead_sound {tn td W ν : ℕ} (tdpos : 0 < td) {x y : Encl}
    (checked : dirichletHead tn td W ν = some (x, y)) :
    x.Encloses (headSumC (1/2 + I * (sfrac false tn td : ℝ)) (ν+1)).re ∧
    y.Encloses (headSumC (1/2 + I * (sfrac false tn td : ℝ)) (ν+1)).im := by
  let tab := termTable ν W
  have valid := termTable_valid ν W
  simp only [dirichletHead, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at checked
  obtain ⟨H, hH, S, hS, rfl, rfl⟩ := checked
  have phase := anglesAux_valid (W := W) valid (valid.H H hH)
    (Fx.ofRat_encloses valid.Q tdpos false (a := tn)) (ν + 1) #[]
      (fun i hi => (by simp at hi))
  obtain ⟨realPart, sinePart⟩ := sumTerms_encloses valid phase ν S hS
  have ranges : Finset.Ico 1 (ν+1) = Finset.Icc 1 ν := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  let t := sfrac false tn td
  have re : (headSumC (1/2 + I * (t : ℂ)) (ν+1)).re =
      ∑ n ∈ Finset.Icc 1 ν, Real.cos (t * Real.log n) * (Real.sqrt n)⁻¹ := by
    rw [headSumC, ranges, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [cpow_neg_s_mk t tn td n rfl (Nat.ble_eq.mpr (Finset.mem_Icc.mp hn).1)]
    simp [t, sfrac_false_div, mul_comm]
  have im : (headSumC (1/2 + I * (t : ℂ)) (ν+1)).im =
      -(∑ n ∈ Finset.Icc 1 ν, Real.sin (t * Real.log n) * (Real.sqrt n)⁻¹) := by
    rw [headSumC, ranges, Complex.im_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [cpow_neg_s_mk t tn td n rfl (Nat.ble_eq.mpr (Finset.mem_Icc.mp hn).1)]
    simp [t, sfrac_false_div, mul_comm]
  rw [show (sfrac false tn td : ℝ) = t from rfl, re, im]
  exact ⟨Fx.toEncl_encloses realPart, Fx.toEncl_encloses (Fx.neg_encloses sinePart)⟩

/-- A native proposal of the literal fields is sufficient only when the
    kernel itself reduces this Boolean check to true. -/
theorem dirichletHead_checked (t : ℝ) (tn td W ν : ℕ)
    (ht : t = sfrac false tn td) (hd : Nat.ble 1 td = true) (x y : Encl)
    (checked : decide (dirichletHead tn td W ν = some (x, y)) = true) :
    Enclosure.Complex.IsNear (headSumC (1/2 + I * (t : ℂ)) (ν+1))
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  subst t
  exact dirichletHead_sound (Nat.le_of_ble_eq_true hd) (of_decide_eq_true checked)

end BSN
