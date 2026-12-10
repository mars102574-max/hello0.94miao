import Buthe.StageTwo.GramCount
import Zeta.Certificate.NamedRS
import Zeta.Zeros.IntervalRS

namespace Buthe.StageTwo.ZetaWindow

open Complex Set Zeta.Certificates

theorem prefix_gain {a b : ℝ} (ha : 0 ≤ a)
    (witness : ∃ t ∈ Ioo a b, riemannZeta (1 / 2 + I * t) = 0) :
    riemannZeta.N a + 1 ≤ riemannZeta.N b := by
  obtain ⟨t, ht, hz⟩ := witness
  linarith [riemannZeta.N_mono ht.1.le, riemannZeta.N_add_one_le_of_zero (ha.trans_lt ht.1) hz ht.2]

theorem prefix_gain_append {a b c d : ℝ} {m n : ℕ}
    (left : riemannZeta.N a + m ≤ riemannZeta.N b)
    (right : riemannZeta.N c + n ≤ riemannZeta.N d) (seam : b ≤ c) :
    riemannZeta.N a + (m + n : ℕ) ≤ riemannZeta.N d := by
  push_cast
  linarith [riemannZeta.N_mono seam]

/-- Wide witness intervals in thousandths are used only to bound a prefix
    count. They are never exported as the Q80 coordinates of a window. -/
macro "count_em " a:num b:num " cutoffs " l:num r:num " orders " p:num q:num : tactic =>
  `(tactic| exact riemannZeta.exists_zero_of_zIntervalEM_certificate
    ({ fst := ($a : ℝ)/1000, snd := ($b : ℝ)/1000, fst_le_snd := by norm_num,
       fstCutoff := $l, sndCutoff := $r, fstBernoulli := $p, sndBernoulli := $q } : ZIntervalEM)
    { fst_nonneg := by norm_num, fstCutoff_pos := by decide, sndCutoff_pos := by decide,
      fstBernoulli_pos := by decide, sndBernoulli_pos := by decide,
      is_sign_change := by hardy_sign_change, fst_error := by hardy_error_ok_full,
      snd_error := by hardy_error_ok_full })

macro "count_rs " a:num b:num : tactic =>
  `(tactic| exact riemannZeta.exists_zero_of_zIntervalRS_certificate
    ({ fst := ($a : ℝ)/1000, snd := ($b : ℝ)/1000, fst_le_snd := by norm_num } : ZIntervalRS)
    { le_fst := by change 32 * Real.pi ≤ ($a : ℝ)/1000; linarith [Real.pi_lt_four],
      is_sign_change := by hardy_sign_change_rs, fst_error := by hardy_error_ok_rs,
      snd_error := by hardy_error_ok_rs })

end Buthe.StageTwo.ZetaWindow
