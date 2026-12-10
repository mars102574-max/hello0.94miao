import Buthe.StageTwo.HighEndpoint
import Buthe.StageTwo.EndpointCertificate

namespace Buthe.StageTwo.HighEndpoint
open Enclosure Set Complex ZetaWindow

/-- The costly approximation and all its error terms are inputs to this Boolean
    only through proved enclosures for this particular endpoint. -/
structure Endpoint where
  tn : Nat
  emOrder : Nat
  sumLimit : Nat
  majorant : Nat
  re : Native.Encl
  im : Native.Encl
  rotated : Native.Encl

def Endpoint.ok (e : Endpoint) : Bool :=
  decide (0 < e.tn) && decide (1 ≤ e.sumLimit) &&
    decide (e.tn + (2*e.emOrder+2)*2^80 ≤ e.majorant*2^80) &&
    marginOK e.tn (2^80) e.emOrder e.sumLimit e.majorant e.re e.im e.rotated

def Endpoint.HasEnclosures (e : Endpoint) : Prop :=
  let t := sfrac false e.tn (2^80)
  let z := zetaApproximant (1/2+I*t) e.emOrder e.sumLimit
  let θ := riemannSiegelThetaApproximant 2 0 t
  e.re.Encloses z.re ∧ e.im.Encloses z.im ∧ e.rotated.Encloses (Real.cos θ*z.re-Real.sin θ*z.im)

theorem Endpoint.sign {e : Endpoint} (h : e.HasEnclosures) (cert : e.ok = true) :
    let t := sfrac false e.tn (2^80)
    if e.rotated.neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t := by
  simp only [Endpoint.ok, Bool.and_eq_true, decide_eq_true_eq] at cert
  exact sign_of_grid _ _ _ _ _ _ _ _ cert.1.1.1 (by decide) cert.1.1.2 cert.1.2 h.1 h.2.1 h.2.2 cert.2

/-- One Boolean for the full group of frozen boxes. Both numeric margins, their
    orientation and their exact Q80 coordinates are bound to each individual box. -/
def checkRows : List Bracket → List (Endpoint × Endpoint) → Bool
  | [], [] => true
  | b :: bs, (l,r) :: rs =>
      decide (b.lo = l.tn ∧ b.hi = r.tn ∧ b.lo ≤ b.hi ∧ l.rotated.neg ≠ r.rotated.neg) &&
        l.ok && r.ok && checkRows bs rs
  | _, _ => false

def RowEnclosures : List (Endpoint × Endpoint) → Prop
  | [] => True
  | (l,r) :: rest => l.HasEnclosures ∧ r.HasEnclosures ∧ RowEnclosures rest

private theorem zero_of_signs (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (opposite : Zeta.hardyZ a * Zeta.hardyZ b < 0) :
    ∃ t ∈ Ioo a b, riemannZeta (1/2+I*t) = 0 := by
  have cont : ContinuousOn Zeta.hardyZ (Icc a b) :=
    continuousOn_hardyZ.mono fun t ht => ha.trans ht.1
  obtain ⟨t, ht, zero⟩ : ∃ t ∈ Icc a b, Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp opposite with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hab cont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hab cont ⟨hn.le, hp.le⟩
  have nz := ne_of_lt opposite
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun eq => left_ne_zero_of_mul nz (eq ▸ zero)),
    lt_of_le_of_ne ht.2 (fun eq => right_ne_zero_of_mul nz (eq ▸ zero))⟩,
    (hardyZ_eq_zero_iff_riemannZeta (ha.trans ht.1)).mp zero⟩

theorem hasZero_of_grid_signs (lo hi : ℕ) (ordered : Nat.ble lo hi = true)
    (opposite : Zeta.hardyZ (sfrac false lo 1208925819614629174706176) *
      Zeta.hardyZ (sfrac false hi 1208925819614629174706176) < 0) :
    HasZero ⟨lo, hi⟩ := by
  have coord (n : ℕ) : (q80 n : ℝ) = sfrac false n 1208925819614629174706176 := by
    norm_num [q80, sfrac]
  refine hasZero_of_interior (b := ⟨lo,hi⟩) (a := sfrac false lo 1208925819614629174706176)
    (c := sfrac false hi 1208925819614629174706176) (coord lo).le (coord hi).ge
    (zero_of_signs _ _ ?_ ?_ opposite)
  · rw [sfrac_false_div]; positivity
  · simp only [sfrac_false_div]
    gcongr
    exact Nat.le_of_ble_eq_true ordered

private theorem witnessed {l r : Endpoint} (hl : l.HasEnclosures) (hr : r.HasEnclosures)
    (left : l.ok = true) (right : r.ok = true) (ord : l.tn ≤ r.tn)
    (opp : l.rotated.neg ≠ r.rotated.neg) : HasZero ⟨l.tn,r.tn⟩ := by
  apply hasZero_of_grid_signs _ _ (Nat.ble_eq.mpr ord)
  have ls := Endpoint.sign hl left
  have rs := Endpoint.sign hr right
  cases h : l.rotated.neg <;> cases h' : r.rotated.neg <;> simp [h,h'] at opp ls rs
  · exact mul_neg_of_pos_of_neg ls rs
  · exact mul_neg_of_neg_of_pos ls rs

theorem checkRows_sound {boxes : List Bracket} {rows : List (Endpoint × Endpoint)}
    (evidence : RowEnclosures rows) (ok : checkRows boxes rows = true) :
    ∀ b ∈ boxes, HasZero b := by
  induction boxes generalizing rows with
  | nil => simp
  | cons b bs ih =>
    cases rows with
    | nil => simp [checkRows] at ok
    | cons row rs =>
      obtain ⟨l,r⟩ := row
      simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨lo,hi,ord,opp⟩,hl⟩,hr⟩,rest⟩ := ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · change HasZero ⟨z.lo,z.hi⟩
        rw [lo,hi]
        exact witnessed evidence.1 evidence.2.1 hl hr (by simpa only [lo,hi] using ord) opp
      · exact ih evidence.2.2 rest z h

end Buthe.StageTwo.HighEndpoint
