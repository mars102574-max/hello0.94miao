import Buthe.StageTwo.SliceCertificate
import Zeta.Gram.ZeroCounting
import Zeta.Certificate.Named

namespace Buthe.StageTwo

open Complex Set

theorem WindowCertificate.theta_eq_continuous_argument {t : ℝ} (ht : 0 ≤ t) :
    WindowCertificate.riemannSiegelTheta t = _root_.riemannSiegelTheta t := by
  let path (u : ℝ) : ℂ := 1 / 4 + I * ((u : ℂ) / 2)
  let f (u : ℝ) : ℝ := (digamma (path u)).re / 2
  have hc : Continuous f := by
    apply Continuous.div_const
    apply Complex.continuous_re.comp
    refine continuous_iff_continuousAt.mpr (fun u => ?_)
    have hre : 0 < (path u).re := by simp [path]
    exact (differentiableAt_digamma hre).continuousAt.comp (show ContinuousAt path u by
      dsimp [path]
      fun_prop)
  have hc' : Continuous (fun u => f u - Real.log Real.pi / 2) := hc.sub continuous_const
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (continuousOn_riemannSiegelTheta.mono fun _ hx => hx.1)
    (fun u hu => by
      have h := hasDerivAt_riemannSiegelTheta hu.1
      convert h using 1
      dsimp [f, path]
      ring)
    (hc'.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 t) intervalIntegrable_const,
    intervalIntegral.integral_const, riemannSiegelTheta_zero] at integral
  have heq (u : ℝ) : 1 / 4 + (u : ℂ) * I / 2 = path u := by unfold path; ring
  simp_rw [WindowCertificate.riemannSiegelTheta, heq, ← digamma_def]
  change (∫ u in 0..t, f u) - t / 2 * Real.log Real.pi = _
  simpa only [sub_zero, smul_eq_mul] using
    (show (∫ u in 0..t, f u) - t / 2 * Real.log Real.pi = _ from by
      simp only [sub_zero, smul_eq_mul] at integral
      linarith)

namespace WindowCertificate

open Zeta.Certificates

theorem Boundary.hasExactHeight_fixed (id q : ℕ) :
    (⟨id, .fixed q, q, q⟩ : Boundary).HasExactHeight := by
  exact ⟨le_rfl, le_rfl⟩

theorem Boundary.exactGram_of_certificate {b : Boundary} {G : GramPoint}
    (key : b.key = .gram G.idx) (left : G.fst = (ZetaWindow.q80 b.lo : ℝ))
    (right : G.snd = (ZetaWindow.q80 b.hi : ℝ)) (high : 7 ≤ G.fst)
    (cert : G.Certificate) : b.HasExactHeight := by
  rw [Boundary.HasExactHeight, key]
  have cont : ContinuousOn _root_.riemannSiegelTheta (Icc G.fst G.snd) :=
    continuousOn_riemannSiegelTheta.mono fun x hx => le_trans cert.fst_nonneg hx.1
  obtain ⟨t, ht, hθ⟩ := intermediate_value_Icc G.fst_le_snd cont
    ⟨(GramPoint.certificate_theta_left_lt cert).le, (GramPoint.certificate_theta_right_gt cert).le⟩
  have t7 := high.trans ht.1
  have t0 := cert.fst_nonneg.trans ht.1
  refine ⟨t, ⟨?_, t7, (theta_eq_continuous_argument t0).trans hθ⟩, ?_⟩
  · rw [Boundary.encloses, ← left, ← right]
    exact ht
  · intro u hu
    apply strictMonoOn_riemannSiegelTheta_gramDomain.injOn hu.2.1 t7
    exact (theta_eq_continuous_argument ((by norm_num : (0:ℝ) ≤ 7).trans hu.2.1)).symm.trans
      (hu.2.2.trans hθ.symm)

end WindowCertificate

end Buthe.StageTwo
