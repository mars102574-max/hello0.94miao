import Buthe.StageTwo.PrefixCount
import Buthe.StageTwo.CountIntervals

namespace Buthe.StageTwo.WindowTuring
open Real Set Complex Filter MeasureTheory
open Zeta.Certificates

noncomputable def area (a b : ℝ) : ℝ := ∫ t in a..b, argZeta t

private theorem explicit_ae {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), riemannZeta.N t = riemannSiegelTheta t / π + 1 + argZeta t := by
  filter_upwards [(finite_setOf_riemannZeta_zero_ray_Icc ha hab).countable.ae_notMem
    (volume.restrict (Icc a b)), ae_restrict_mem measurableSet_Icc] with t hn ht
  apply riemannZeta.N_eq_of_forall_re_mem_Ico (ha.trans_le ht.1)
  intro σ hσ hz
  exact hn ⟨⟨σ, hσ.1, hz⟩, ht⟩

theorem area_add {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    area a b + area b c = area a c :=
  intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_argZeta ha hab)
    (intervalIntegrable_argZeta (ha.trans_le hab) hbc)

theorem cell_upper {a b : ℝ} {v u : ℤ} {d : ℕ} (hd : 0 < d)
    (ha : 7 ≤ a) (hab : a ≤ b) (hn : riemannZeta.N b ≤ v)
    (htheta : (u : ℝ) / d * π ≤ riemannSiegelTheta a) :
    area a b ≤ (b-a) * (v - 1 - (u : ℝ)/d) := by
  have h0 : 0 < a := by linarith
  have hp : (u : ℝ)/d ≤ riemannSiegelTheta a/π := (le_div_iff₀ Real.pi_pos).2 htheta
  have pointwise : argZeta ≤ᵐ[volume.restrict (Icc a b)] (fun _ ↦ (v : ℝ)-1-(u : ℝ)/d) := by
    filter_upwards [explicit_ae h0 hab, ae_restrict_mem measurableSet_Icc] with t he ht
    have h1 := (strictMonoOn_riemannSiegelTheta_gramDomain.monotoneOn
      (show a ∈ Ici (7:ℝ) from ha) (show t ∈ Ici (7:ℝ) from ha.trans ht.1) ht.1)
    have h2 := riemannZeta.N_mono ht.2
    have h3 : riemannSiegelTheta a / π ≤ riemannSiegelTheta t / π := by gcongr
    linarith
  have h := intervalIntegral.integral_mono_ae_restrict hab (intervalIntegrable_argZeta h0 hab)
    intervalIntegrable_const pointwise
  simpa only [area, intervalIntegral.integral_const, smul_eq_mul] using h

theorem cell_lower {a b : ℝ} {v u : ℤ} {d : ℕ} (hd : 0 < d)
    (ha : 7 ≤ a) (hab : a ≤ b) (hn : (v : ℝ) ≤ riemannZeta.N a)
    (htheta : riemannSiegelTheta b ≤ (u : ℝ) / d * π) :
    (b-a) * (v - 1 - (u : ℝ)/d) ≤ area a b := by
  have h0 : 0 < a := by linarith
  have hp : riemannSiegelTheta b/π ≤ (u : ℝ)/d := (div_le_iff₀ Real.pi_pos).2 htheta
  have pointwise : (fun _ ↦ (v : ℝ)-1-(u : ℝ)/d) ≤ᵐ[volume.restrict (Icc a b)] argZeta := by
    filter_upwards [explicit_ae h0 hab, ae_restrict_mem measurableSet_Icc] with t he ht
    have h1 := (strictMonoOn_riemannSiegelTheta_gramDomain.monotoneOn
      (show t ∈ Ici (7:ℝ) from ha.trans ht.1) (show b ∈ Ici (7:ℝ) from ha.trans hab) ht.2)
    have h2 := riemannZeta.N_mono ht.1
    have h3 : riemannSiegelTheta t / π ≤ riemannSiegelTheta b / π := by gcongr
    linarith
  have h := intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
    (intervalIntegrable_argZeta h0 hab) pointwise
  simpa only [area, intervalIntegral.integral_const, smul_eq_mul] using h

theorem lower_prefix {a b : ℝ} {K : ℕ} {cost : ℝ} (ha : 168*π < a) (hab : a < b)
    (budget : 5 + 0.128 * Real.log (b / (2 * π)) ≤ cost)
    (failure : riemannZeta.N b ≤ (K : ℝ) - 1 → area a b < -cost) : (K : ℝ) ≤ riemannZeta.N b := by
  by_contra! contra
  have small : riemannZeta.N b ≤ (K : ℝ) - 1 := by
    obtain ⟨n, hn⟩ := riemannZeta.exists_intCast_N b
    rw [hn] at contra ⊢
    exact_mod_cast (show n ≤ (K : ℤ) - 1 by exact Int.le_sub_one_of_lt (by exact_mod_cast contra))
  have h := (abs_le.mp (norm_integral_argZeta_le_five_unconditional ha hab)).1
  have hh := failure small
  unfold area at hh
  linarith

theorem upper_prefix {a b : ℝ} {K : ℕ} {cost : ℝ} (ha : 168*π < a) (hab : a < b)
    (budget : 5 + 0.128 * Real.log (b / (2 * π)) ≤ cost)
    (failure : (K : ℝ) + 1 ≤ riemannZeta.N a → cost < area a b) : riemannZeta.N a ≤ (K : ℝ) := by
  by_contra! contra
  have large : (K : ℝ) + 1 ≤ riemannZeta.N a := by
    obtain ⟨n, hn⟩ := riemannZeta.exists_intCast_N a
    rw [hn] at contra ⊢
    exact_mod_cast (show (K : ℤ) + 1 ≤ n by exact Int.add_one_le_of_lt (by exact_mod_cast contra))
  have h := (abs_le.mp (norm_integral_argZeta_le_five_unconditional ha hab)).2
  have hh := failure large
  unfold area at hh
  linarith

open Real Complex Zeta.Certificates BSN Enclosure Lean Meta Elab Tactic

elab "phase_margin" : tactic => do
  let ty ← (← getMainGoal).getType
  let_expr GT.gt _ _ lhs rhs := ty | throwError "expected phase margin"
  let_expr HSub.hSub _ _ _ _ a b := lhs | throwError "expected phase difference"
  let thetaLeft := a.getAppFn.constName? == some ``riemannSiegelThetaApproximant
  let (thetaExpr, piExpr) := if thetaLeft then (a,b) else (b,a)
  let targs := thetaExpr.getAppArgs
  let args := rhs.getAppArgs
  unless args.size == 3 && targs.size == 3 do throwError "invalid phase bound"
  let some m ← natLit? targs[0]! | throwError "expected literal order"
  let some n ← natLit? targs[1]! | throwError "expected literal shift"
  let (tn, tv, td, ht, te) ← recognizeRat' targs[2]!
  let_expr HMul.hMul _ _ _ _ x pi := piExpr | throwError "expected rational multiple of pi"
  unless pi.isConstOf ``Real.pi do throwError "expected pi"
  let (neg, num, den, hx, xe) ← recognizeRat' x
  if neg || tn then throwError "expected nonnegative rational"
  let scale := 2^145
  let theta ← mkThetaApproxNamed te ht tv td m n scale
  let ratio ← ofEqNearHe xe hx (← mkConstNear num den)
  let multiple ← mulNear ratio (← mkPiNear scale)
  let diff ← if thetaLeft then subNear theta multiple else subNear multiple theta
  let err ← mkThetaErrNamed' te ht tv td m n scale
  let D := diff
  let E := err
  let proof := mkAppN (mkConst ``gt_of_isNear)
    #[lhs,rhs,toExpr D.neg,toExpr E.neg,natLitShared D.cn,natLitShared D.cd,natLitShared D.rn,
      natLitShared D.rd,natLitShared E.cn,natLitShared E.cd,natLitShared E.rn,natLitShared E.rd,
      D.proof,E.proof,BSN.reflBoolTrue,BSN.reflBoolTrue,BSN.reflBoolTrue,BSN.reflBoolTrue,BSN.reflBoolTrue]
  liftMetaFinishingTactic (·.assign proof)

theorem phase_low {x q : ℝ} (hx : 0 ≤ x)
    (margin : riemannSiegelThetaApproximant 4 0 x - q * π >
      riemannSiegelThetaStirlingErrorBound' 4 0 x) : q * π ≤ riemannSiegelTheta x := by
  have h := abs_le.mp (abs_riemannSiegelTheta_sub_stirling_shift_le' (N:=0) (by decide : 1 ≤ 4) hx)
  linarith [h.1]

theorem phase_high {x q : ℝ} (hx : 0 ≤ x)
    (margin : q * π - riemannSiegelThetaApproximant 4 0 x >
      riemannSiegelThetaStirlingErrorBound' 4 0 x) : riemannSiegelTheta x ≤ q * π := by
  have h := abs_le.mp (abs_riemannSiegelTheta_sub_stirling_shift_le' (N:=0) (by decide : 1 ≤ 4) hx)
  linarith [h.2]


theorem log_budget {b : ℝ} (hb : 0 < b) (hi : b ≤ 40000000000) :
    5 + 0.128 * Real.log (b/(2*π)) ≤ 10 := by
  have hp : 0 < b/(2*π) := by positivity
  have exp30 : (40000000000 : ℝ) < Real.exp 30 := by
    rw [show (30 : ℝ) = (30 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27/10)
      (show (27 : ℝ)/10 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 30
    linarith only [h, (by norm_num : (40000000000:ℝ) < (27/10 : ℝ)^30)]
  have hsmall : b / (2*π) < Real.exp 30 := by
    apply lt_of_le_of_lt _ exp30
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*π)).2
    linarith [Real.pi_gt_three]
  linarith [(Real.log_lt_iff_lt_exp hp).2 hsmall]

theorem clip_left {b : WindowCertificate.Boundary} {a : ℝ} {n : ℕ}
    (edge : b.HasExactHeight) (le : a ≤ (ZetaWindow.q80 b.lo : ℝ))
    (hpref : (n : ℝ) ≤ riemannZeta.N a) : (n : ℝ) ≤ riemannZeta.N b.height :=
  hpref.trans (riemannZeta.N_mono (le.trans (WindowCertificate.Boundary.encloses_height edge).1))

theorem clip_right {b : WindowCertificate.Boundary} {a : ℝ} {n : ℕ}
    (edge : b.HasExactHeight) (lt : (ZetaWindow.q80 b.hi : ℝ) < a)
    (hpref : riemannZeta.N a ≤ (n : ℝ)) : ZetaWindow.count 0 b.height ≤ n := by
  exact_mod_cast (ZetaWindow.count_prefix_le_N ((WindowCertificate.Boundary.encloses_height edge).2.trans_lt lt)).trans hpref


theorem area_upper_join {a b c p q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : area a b ≤ p) (k : area b c ≤ q) : area a c ≤ p + q := by
  rw [← area_add ha hab hbc]
  exact add_le_add h k

theorem area_lower_join {a b c p q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : p ≤ area a b) (k : q ≤ area b c) : p + q ≤ area a c := by
  rw [← area_add ha hab hbc]
  exact add_le_add h k

/-- Join independently generated row blocks against exactly the frozen coordinate sequence. -/
theorem row_append {a b : List Bracket}
    (ha : ∀ x ∈ a, ZetaWindow.HasZero x) (hb : ∀ x ∈ b, ZetaWindow.HasZero x) :
    ∀ x ∈ a ++ b, ZetaWindow.HasZero x := by
  intro x hx
  exact (List.mem_append.mp hx).elim (ha x) (hb x)

end Buthe.StageTwo.WindowTuring
