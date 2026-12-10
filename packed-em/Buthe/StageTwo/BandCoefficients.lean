import Buthe.StageTwo.SharedBand

namespace Buthe.StageTwo.SharedBand

open Complex Finset Native Enclosure

abbrev Rect := Fx × Fx

instance : Inhabited Rect := ⟨(Fx.zero, Fx.zero)⟩

def Rect.Contains (Q : ℕ) (a : Rect) (z : ℂ) : Prop :=
  a.1.Encloses Q z.re ∧ a.2.Encloses Q z.im

private def nextPower (Q : ℕ) (gap : Fx) (v : Rect) : Rect :=
  (Fx.mulExact Q v.2 gap, (Fx.mulExact Q v.1 gap).neg)

/-- Add all K derivatives of one frequency in one pass. The log, phase and
    inverse square root are computed just once for this row. -/
def addPowers (Q : ℕ) (gap : Fx) (v : Rect) : List Rect → List Rect
  | [] => []
  | c :: cs => (c.1.add v.1, c.2.add v.2) :: addPowers Q gap (nextPower Q gap v) cs

private theorem nextPower_sound {Q : ℕ} (q : 0 < Q) {gap : Fx} {g : ℝ}
    {v : Rect} {z : ℂ} (hg : gap.Encloses Q g) (hv : v.Contains Q z) :
    (nextPower Q gap v).Contains Q (z * (-I * (g : ℂ))) := by
  constructor
  · simpa [nextPower, Complex.mul_re, Complex.mul_im] using Fx.mulExact_encloses q hv.2 hg
  · simpa [nextPower, Complex.mul_re, Complex.mul_im] using
      Fx.neg_encloses (Fx.mulExact_encloses q hv.1 hg)

private theorem addPowers_sound {Q : ℕ} (q : 0 < Q) {gap : Fx} {g : ℝ}
    (hg : gap.Encloses Q g) (cs : List Rect) (v : Rect) (z : ℂ) (f : ℕ → ℂ)
    (hv : v.Contains Q z) (hc : ∀ k < cs.length, (cs[k]!).Contains Q (f k)) :
    ∀ k < cs.length, ((addPowers Q gap v cs)[k]!).Contains Q
      (f k + z * (-I * (g:ℂ))^k) := by
  induction cs generalizing v z f with
  | nil => simp
  | cons c cs ih =>
    intro k hk
    cases k with
    | zero =>
      have h := hc 0 (by simp)
      simp only [List.getElem!_cons_zero] at h
      simpa [addPowers, Rect.Contains] using
        And.intro (Fx.add_encloses h.1 hv.1) (Fx.add_encloses h.2 hv.2)
    | succ k =>
      have h := ih (nextPower Q gap v) _ (fun j => f (j+1)) (nextPower_sound q hg hv)
        (fun j hj => by simpa using hc (j+1) (by simpa using hj))
        k (by simpa using hk)
      simpa [addPowers, pow_succ', mul_assoc] using h

@[simp] theorem length_addPowers (Q : ℕ) (gap : Fx) (v : Rect) (cs : List Rect) :
    (addPowers Q gap v cs).length = cs.length := by
  induction cs generalizing v <;> simp_all [addPowers]

private def frequency (cn cd W n : ℕ) (H anchor : Fx) : Option (Fx × Rect) := do
  let Q := dyadic W
  let L ← (logNat n W).bind (Fx.ofEncl Q)
  let R ← (invSqrtNat n Q).bind (Fx.ofEncl Q)
  let (C,S) ← Fx.cosSin Q H (Fx.mul Q (Fx.ofRat false cn cd Q) L)
  return (L.sub anchor, Fx.mul Q C R, (Fx.mul Q S R).neg)

private theorem frequency_sound {cn cd W n : ℕ} {H anchor gap : Fx} {v : Rect} {l : ℝ}
    (hd : 0 < cd) (hn : 0 < n) (hH : H.Encloses (dyadic W) (Real.pi / 2))
    (hl : anchor.Encloses (dyadic W) l) (ok : frequency cn cd W n H anchor = some (gap,v)) :
    gap.Encloses (dyadic W) (Real.log n - l) ∧
    v.Contains (dyadic W) ((n : ℂ)^(-(1/2 + I*(sfrac false cn cd : ℝ)))) := by
  obtain ⟨L,⟨le,hle,hL⟩,R,⟨r,hr,hR⟩,cs,hcs,eq⟩ := by
    simpa only [frequency, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using ok
  cases eq
  have q := dyadic_pos W
  have lg := Fx.ofEncl_encloses q (logNat_encloses hle) hL
  have inv := Fx.ofEncl_encloses q (invSqrtNat_encloses hr) hR
  obtain ⟨hc,hs⟩ := Fx.cosSin_encloses q hH
    (Fx.mul_encloses q (Fx.ofRat_encloses q hd false (a := cn)) lg) hcs
  refine ⟨Fx.sub_encloses lg hl, ?_⟩
  rw [BSN.cpow_neg_s_mk _ cn cd n rfl (Nat.ble_eq.mpr hn)]
  exact ⟨by simpa [sfrac_false_div, mul_comm] using Fx.mul_encloses q hc inv,
    by simpa [sfrac_false_div, mul_comm] using Fx.neg_encloses (Fx.mul_encloses q hs inv)⟩

private def sweep (cn cd W K first start : ℕ) (H anchor : Fx) :
    ℕ → Option (List Rect)
  | 0 => some (List.replicate K (Fx.zero, Fx.zero))
  | len+1 => do
    let cs ← sweep cn cd W K first start H anchor len
    let (gap,v) ← frequency cn cd W (start+len) H anchor
    return addPowers (dyadic W) gap v cs

/-- A page can be computed independently while keeping the frequency anchor
    and height centre of the whole coefficient packet. -/
def coefficientPage (cn cd W K first start len : ℕ) : Option (List Rect) := do
  let Q := dyadic W
  let H ← (Fx.ofEncl Q piEncl).map (Fx.divNat 2)
  let anchor ← (logNat first W).bind (Fx.ofEncl Q)
  sweep cn cd W K first start H anchor len

noncomputable def partialCoefficient (center : ℝ) (first start len k : ℕ) : ℂ :=
  ∑ n ∈ Ico start (start+len), (n : ℂ)^(-(1/2+I*center)) *
    (-I * ((Real.log n - Real.log first : ℝ) : ℂ))^k

private theorem sweep_sound {cn cd W K first start : ℕ} {H anchor : Fx} (hd : 0 < cd)
    (hs : 0 < start) (hH : H.Encloses (dyadic W) (Real.pi/2))
    (ha : anchor.Encloses (dyadic W) (Real.log first)) :
    ∀ len cs, sweep cn cd W K first start H anchor len = some cs →
      cs.length = K ∧ ∀ k < K, (cs[k]!).Contains (dyadic W)
        (partialCoefficient (sfrac false cn cd) first start len k)
  | 0, cs, h => by
    simp only [sweep, Option.some.injEq] at h
    subst cs
    refine ⟨List.length_replicate, ?_⟩
    intro k hk
    simp [partialCoefficient, getElem!_pos, hk, Rect.Contains, Fx.zero_encloses]
  | len+1, cs, h => by
    obtain ⟨prev,hp,p,hv,rfl⟩ := by
      simpa only [sweep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using h
    obtain ⟨sz,prevGood⟩ := sweep_sound hd hs hH ha len prev hp
    obtain ⟨hg,term⟩ := frequency_sound hd (show 0 < start+len by omega) hH ha hv
    refine ⟨(length_addPowers ..).trans sz, ?_⟩
    intro k hk
    have v := addPowers_sound (dyadic_pos W) hg prev _ _ _
      term (fun j hj => prevGood j (sz ▸ hj)) k (sz.symm ▸ hk)
    simpa only [partialCoefficient, ← Nat.add_assoc,
      Finset.sum_Ico_succ_top (Nat.le_add_right start len)] using v

theorem coefficientPage_sound {cn cd W K first start len : ℕ} {cs : List Rect}
    (hd : 0 < cd) (hs : 0 < start) (ok : coefficientPage cn cd W K first start len = some cs) :
    cs.length = K ∧ ∀ k < K, (cs[k]!).Contains (dyadic W)
      (partialCoefficient (sfrac false cn cd) first start len k) := by
  obtain ⟨H,hH,A,⟨lg,hl,hA⟩,h⟩ := by
    simpa only [coefficientPage, bind, Option.bind_eq_some_iff] using ok
  exact sweep_sound hd hs (halfPi_encloses hH)
    (Fx.ofEncl_encloses (dyadic_pos W) (logNat_encloses hl) hA) len cs h

end Buthe.StageTwo.SharedBand
