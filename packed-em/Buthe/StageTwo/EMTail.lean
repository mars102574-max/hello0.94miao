import Zeta.Certificate.Bernoulli
import Zeta.Certificate.HardyZDefs
import Native.Fix

namespace Buthe.StageTwo.HighEndpoint.EMTail

open Complex Native Enclosure

/-- The Bernoulli entries depend only on the expansion order. -/
structure Entry where
  neg : Bool
  num : Nat
  den : Nat

def Entry.value (b : Entry) : ℚ :=
  (if b.neg then -(b.num : ℚ) else b.num) / b.den

def GoodFrom (k : Nat) : List Entry → Prop
  | [] => True
  | b :: bs => (bernoulli (2*k) : ℝ) = sfrac b.neg b.num b.den ∧ GoodFrom (k+1) bs

private theorem good_take {k : Nat} {bs : List Entry} (h : GoodFrom k bs) (n : Nat) :
    GoodFrom k (bs.take n) := by
  induction n generalizing k bs with
  | zero => trivial
  | succ n ih =>
    cases bs with
    | nil => trivial
    | cons b bs => exact ⟨h.1, ih h.2⟩

private theorem entry_cast (b : Entry) : (b.value : ℝ) = sfrac b.neg b.num b.den := by
  rcases b with ⟨neg, n, d⟩
  cases neg <;> simp [Entry.value, sfrac, neg_div]

abbrev Pair := ℚ × ℚ
private noncomputable def embed (z : Pair) : ℂ := ⟨z.1, z.2⟩
private def plus (a b : Pair) : Pair := (a.1+b.1, a.2+b.2)
private def times (a b : Pair) : Pair := (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)
private def scale (r : ℚ) (a : Pair) : Pair := (r*a.1, r*a.2)

private theorem plus_eq (a b : Pair) : embed (plus a b) = embed a + embed b := by
  apply Complex.ext <;> simp [plus, embed, Complex.add_re, Complex.add_im]

private theorem times_eq (a b : Pair) : embed (times a b) = embed a * embed b := by
  apply Complex.ext <;> simp [times, embed, Complex.mul_re, Complex.mul_im]

private theorem scale_eq (r : ℚ) (a : Pair) : embed (scale r a) = (r : ℂ) * embed a := by
  apply Complex.ext <;> simp [scale, embed, Complex.mul_re, Complex.mul_im]

private def factor (t : ℚ) (N j : Nat) : Pair := (((1/2 : ℚ)+j)/N, t/N)
private noncomputable def point (t : ℚ) : ℂ := 1/2+I*(t : ℝ)

private theorem factor_eq (t : ℚ) (N j : Nat) :
    embed (factor t N j) = (point t + j) * ((N : ℂ)⁻¹) := by
  apply Complex.ext <;> simp [factor, embed, point, Complex.mul_re, Complex.mul_im, div_eq_mul_inv,
    Complex.add_re, Complex.add_im]
  all_goals
    left
    by_cases h : (N : ℝ) = 0
    · simp [h]
    · field_simp

private noncomputable def rising (s : ℂ) (N n : Nat) : ℂ :=
  (ascPochhammer ℂ n).eval s * ((N : ℂ)^n)⁻¹

private theorem rising_next (s : ℂ) (N n : Nat) :
    rising s N (n+1) = rising s N n * ((s+n) * (N:ℂ)⁻¹) := by
  simp only [rising, ascPochhammer_succ_eval, pow_succ, mul_inv_rev]
  ring

private noncomputable def term (s : ℂ) (N k : Nat) : ℂ :=
  ((bernoulli (2*k) : ℝ) / ((2*k).factorial : ℝ) : ℂ) * rising s N (2*k-1)

private noncomputable def partialSum (s : ℂ) (N m : Nat) : ℂ :=
  ∑ k ∈ Finset.Icc 1 m, term s N k

/-- Carry the normalized rising factorial across successive terms. All inner
    loop operations are rational arithmetic; no tactic builds a proof per term. -/
private def sumFrom (t : ℚ) (N : Nat) (k : Nat) (p : Pair) : List Entry → Pair
  | [] => (0,0)
  | b :: bs =>
    let next := times (times p (factor t N (2*k-1))) (factor t N (2*k))
    plus (scale (b.value / (2*k).factorial) p) (sumFrom t N (k+1) next bs)

private theorem sumFrom_sound (t : ℚ) (N : Nat) {bs : List Entry} {k : Nat} {p : Pair}
    (hk : 0 < k) (good : GoodFrom k bs) (hp : embed p = rising (point t) N (2*k-1)) :
    embed (sumFrom t N k p bs) + partialSum (point t) N (k-1) =
      partialSum (point t) N (k-1+bs.length) := by
  induction bs generalizing k p with
  | nil =>
    change embed (0,0) + _ = _
    rw [show embed (0,0) = 0 by apply Complex.ext <;> simp [embed], zero_add]
    rfl
  | cons b bs ih =>
    let next := times (times p (factor t N (2*k-1))) (factor t N (2*k))
    have step : embed next = rising (point t) N (2*(k+1)-1) := by
      dsimp only [next]
      rw [times_eq, times_eq, hp, factor_eq, factor_eq, ← rising_next]
      rw [show 2*k-1+1 = 2*k by omega, ← rising_next, show 2*k+1 = 2*(k+1)-1 by omega]
    have htail := ih (Nat.succ_pos k) good.2 step
    have hb : (b.value : ℝ) = bernoulli (2*k) := (entry_cast b).trans good.1.symm
    have val : embed (scale (b.value / (2*k).factorial) p) = term (point t) N k := by
      rw [scale_eq, hp, term]
      congr 1
      change (((b.value / ((2*k).factorial : ℚ) : ℚ) : ℝ) : ℂ) = _
      push_cast
      rw [← Complex.ofReal_ratCast b.value, hb]
      push_cast
      rfl
    have add : partialSum (point t) N k =
        partialSum (point t) N (k-1) + term (point t) N k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact Finset.sum_Icc_succ_top (by omega) _
    change embed (plus _ (sumFrom t N (k+1) next bs)) + _ = _
    rw [plus_eq, val]
    simp only [Nat.add_one_sub_one, List.length_cons] at htail ⊢
    rw [show k-1+(bs.length+1) = k+bs.length by omega, ← htail, add]
    ring

open Lean Elab Term Meta in
/-- Read the positive even indices from the exact Bernoulli theorems of the locked library. -/
elab "em_tail_bern_entries%" : term => do
  let mut values := #[]
  for k in [1:49] do
    let id := Name.mkSimple "BSN" ++ Name.mkSimple ("bern_real_" ++ toString k)
    let some (_, _, rhs) := (← getConstInfo id).type.eq? | throwError "invalid Bernoulli theorem {id}"
    let_expr Enclosure.sfrac neg n d := rhs | throwError "missing rational value {id}"
    values := values.push (mkApp3 (mkConst ``Entry.mk) neg n d)
  mkListLit (mkConst ``Entry) values.toList

def table : List Entry := em_tail_bern_entries%

open Lean Elab Tactic Meta in
elab "em_tail_bern_table_proof" : tactic => do
  let mut proof := mkConst ``True.intro
  for k in [1:49] do
    proof ← mkAppM ``And.intro #[mkConst (Name.mkSimple "BSN" ++ Name.mkSimple
      ("bern_real_" ++ toString (49-k))), proof]
  liftMetaFinishingTactic (·.assign proof)

theorem table_good : GoodFrom 1 table := by em_tail_bern_table_proof

/-- Exact rational expression for the full multiplier of N^(-s) in the folded EM sum. -/
def value (tn td N M : Nat) : Pair :=
  let t : ℚ := (tn : ℚ) / td
  let d := td*td+4*(tn*tn)
  let quotient : Pair := (-((2*N*(td*td) : ℕ) : ℚ)/(d:ℚ), -((4*N*(tn*td) : ℕ) : ℚ)/(d:ℚ))
  plus (plus quotient (1/2,0)) (sumFrom t N 1 (factor t N 0) (table.take M))

noncomputable def analytic (s : ℂ) (N M : Nat) : ℂ :=
  (N : ℂ)/(s-1) + 1/2 + ∑ k ∈ Finset.Icc 1 M,
    ((bernoulli (2*k) : ℝ) / ((2*k).factorial : ℝ) : ℂ) *
      (ascPochhammer ℂ (2*k-1)).eval s * ((N : ℂ)^(2*k-1))⁻¹

theorem value_eq (tn td N M : Nat) (hn : 0 < tn) (hd : 0 < td) (order : M ≤ table.length) :
    embed (value tn td N M) = analytic (1/2+I*(sfrac false tn td : ℝ)) N M := by
  let t : ℚ := (tn : ℚ)/td
  have height : (t : ℝ) = sfrac false tn td := by simp [t, sfrac_false_div]
  let s := point t
  have hs : s = 1/2 + I*(sfrac false tn td : ℝ) := by rw [← height]; rfl
  have base : embed (factor t N 0) = rising (point t) N (2*1-1) := by
    rw [factor_eq]
    simp [rising]
  have sum := sumFrom_sound t N (by decide : 0 < 1) (good_take table_good M) base
  simp [partialSum, List.length_take, Nat.min_eq_left order] at sum
  let d := td*td+4*(tn*tn)
  let quotient : Pair := (-((2*N*(td*td) : ℕ) : ℚ)/(d:ℚ), -((4*N*(tn*td) : ℕ) : ℚ)/(d:ℚ))
  have divEq : embed quotient = (N : ℂ) / (s-1) := by
    rw [hs, BSN.N_div_s_sub_one_mk _ tn td N rfl (Nat.ble_eq.mpr hn) (Nat.ble_eq.mpr hd)]
    apply Complex.ext <;> simp [embed, quotient, d, sfrac_true_div]
  have half : embed (1/2,0) = (1/2 : ℂ) := by apply Complex.ext <;> norm_num [embed]
  change embed (plus (plus quotient (1/2,0)) _) = _
  rw [plus_eq, plus_eq, divEq, half, sum, ← hs]
  simp only [analytic, term, rising, mul_assoc, s]

private def asEncl (W : Nat) (r : ℚ) : Encl :=
  (Fx.ofRat (decide (r.num < 0)) r.num.natAbs r.den (dyadic W)).toEncl (dyadic W)

private theorem asEncl_sound (W : Nat) (r : ℚ) : (asEncl W r).Encloses (r : ℝ) := by
  have eq : (r : ℝ) = sfrac (decide (r.num < 0)) r.num.natAbs r.den := by
    rw [Rat.cast_def]
    cases r.num <;> simp [sfrac, Int.cast_negSucc]
    ring
  rw [eq]
  exact Fx.toEncl_encloses (Fx.ofRat_encloses (by unfold dyadic; positivity) r.den_pos _)

def projected (tn td N M W : Nat) : Encl × Encl :=
  let v := value tn td N M
  (asEncl W v.1, asEncl W v.2)

theorem checked (tn td N M W : Nat) (x y : Encl) (hn : 0 < tn) (hd : 0 < td)
    (order : M ≤ table.length) (ok : projected tn td N M W = (x,y)) :
    let s := 1/2+I*(sfrac false tn td : ℝ)
    Enclosure.Complex.IsNear (analytic s N M)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
  dsimp only
  rw [← value_eq tn td N M hn hd order]
  exact ⟨asEncl_sound W _, asEncl_sound W _⟩

/-! ### Bounded-size interval recurrence

Round after every multiplication instead of constructing the exact rational
rising factorial at a Q80 endpoint. The original rational evaluator remains
available for comparison. Every rounding radius is carried into the endpoint
margin; the analytic EM remainder is unchanged. -/

private def ratFx (Q : Nat) (r : ℚ) : Fx :=
  Fx.ofRat (decide (r.num < 0)) r.num.natAbs r.den Q

private theorem ratFx_sound {Q : Nat} (hQ : 0 < Q) (r : ℚ) :
    (ratFx Q r).Encloses Q (r : ℝ) := by
  have eq : (r : ℝ) = sfrac (decide (r.num < 0)) r.num.natAbs r.den := by
    rw [Rat.cast_def]
    cases r.num <;> simp [sfrac, Int.cast_negSucc]
    ring
  rw [eq]
  exact Fx.ofRat_encloses hQ r.den_pos _

private def FixedContains (Q : Nat) (a : Fx × Fx) (z : ℂ) : Prop :=
  a.1.Encloses Q z.re ∧ a.2.Encloses Q z.im

private def plusFx (a b : Fx × Fx) : Fx × Fx :=
  (a.1.add b.1, a.2.add b.2)

private def timesFx (Q : Nat) (a b : Fx × Fx) : Fx × Fx :=
  ((Fx.mulExact Q a.1 b.1).sub (Fx.mulExact Q a.2 b.2),
   (Fx.mulExact Q a.1 b.2).add (Fx.mulExact Q a.2 b.1))

private def scaleFx (Q : Nat) (r : ℚ) (a : Fx × Fx) : Fx × Fx :=
  let v := ratFx Q r
  (Fx.mulExact Q v a.1, Fx.mulExact Q v a.2)

private def factorFx (Q : Nat) (t : ℚ) (N j : Nat) : Fx × Fx :=
  (ratFx Q (((1/2 : ℚ)+j)/N), ratFx Q (t/N))

private theorem plusFx_sound {Q : Nat} {a b : Fx × Fx} {z w : ℂ}
    (ha : FixedContains Q a z) (hb : FixedContains Q b w) :
    FixedContains Q (plusFx a b) (z+w) :=
  ⟨Fx.add_encloses ha.1 hb.1, Fx.add_encloses ha.2 hb.2⟩

private theorem timesFx_sound {Q : Nat} (hQ : 0 < Q) {a b : Fx × Fx} {z w : ℂ}
    (ha : FixedContains Q a z) (hb : FixedContains Q b w) :
    FixedContains Q (timesFx Q a b) (z*w) :=
  ⟨Fx.sub_encloses (Fx.mulExact_encloses hQ ha.1 hb.1) (Fx.mulExact_encloses hQ ha.2 hb.2),
   Fx.add_encloses (Fx.mulExact_encloses hQ ha.1 hb.2) (Fx.mulExact_encloses hQ ha.2 hb.1)⟩

private theorem scaleFx_sound {Q : Nat} (hQ : 0 < Q) (r : ℚ) {a : Fx × Fx} {z : ℂ}
    (ha : FixedContains Q a z) : FixedContains Q (scaleFx Q r a) ((r : ℂ)*z) := by
  constructor
  · simpa [scaleFx, Complex.mul_re] using Fx.mulExact_encloses hQ (ratFx_sound hQ r) ha.1
  · simpa [scaleFx, Complex.mul_im] using Fx.mulExact_encloses hQ (ratFx_sound hQ r) ha.2

private theorem factorFx_sound {Q : Nat} (hQ : 0 < Q) (t : ℚ) (N j : Nat) :
    FixedContains Q (factorFx Q t N j) (embed (factor t N j)) :=
  ⟨ratFx_sound hQ _, ratFx_sound hQ _⟩

private def sumFromFx (Q : Nat) (t : ℚ) (N k : Nat) (p : Fx × Fx) : List Entry → Fx × Fx
  | [] => (Fx.zero, Fx.zero)
  | b :: bs =>
    let next := timesFx Q (timesFx Q p (factorFx Q t N (2*k-1))) (factorFx Q t N (2*k))
    plusFx (scaleFx Q (b.value / (2*k).factorial) p) (sumFromFx Q t N (k+1) next bs)

private theorem sumFromFx_sound {Q : Nat} (hQ : 0 < Q) (t : ℚ) (N : Nat)
    (bs : List Entry) (k : Nat) (p : Pair) (fp : Fx × Fx)
    (hp : FixedContains Q fp (embed p)) :
    FixedContains Q (sumFromFx Q t N k fp bs) (embed (sumFrom t N k p bs)) := by
  induction bs generalizing k p fp with
  | nil => exact ⟨Fx.zero_encloses, Fx.zero_encloses⟩
  | cons b bs ih =>
    simp only [sumFromFx, sumFrom, plus_eq, scale_eq]
    apply plusFx_sound (scaleFx_sound hQ _ hp)
    apply ih
    rw [times_eq, times_eq]
    exact timesFx_sound hQ (timesFx_sound hQ hp (factorFx_sound hQ t N _))
      (factorFx_sound hQ t N _)

private def fixedValue (tn td N M Q : Nat) : Fx × Fx :=
  let t : ℚ := (tn : ℚ) / td
  let d := td*td+4*(tn*tn)
  let quotient := (ratFx Q (-((2*N*(td*td) : ℕ) : ℚ)/(d:ℚ)),
    ratFx Q (-((4*N*(tn*td) : ℕ) : ℚ)/(d:ℚ)))
  plusFx (plusFx quotient (ratFx Q (1/2), Fx.zero))
    (sumFromFx Q t N 1 (factorFx Q t N 0) (table.take M))

private theorem fixedValue_sound (tn td N M Q : Nat) (hQ : 0 < Q) :
    FixedContains Q (fixedValue tn td N M Q) (embed (value tn td N M)) := by
  simp only [fixedValue, value, plus_eq]
  apply plusFx_sound
  · apply plusFx_sound
    · exact ⟨ratFx_sound hQ _, ratFx_sound hQ _⟩
    · exact ⟨ratFx_sound hQ _, Fx.zero_encloses⟩
  · exact sumFromFx_sound hQ _ _ _ _ _ _ (factorFx_sound hQ _ _ _)

/-- Fixed-point EM multiplier with an explicit outward rounding radius. -/
def fixedProjected (tn td N M W : Nat) : Encl × Encl :=
  let Q := dyadic W
  let v := fixedValue tn td N M Q
  (v.1.toEncl Q, v.2.toEncl Q)

theorem fixedChecked (tn td N M W : Nat) (x y : Encl) (hn : 0 < tn) (hd : 0 < td)
    (order : M ≤ table.length) (ok : fixedProjected tn td N M W = (x,y)) :
    let s := 1/2+I*(sfrac false tn td : ℝ)
    Enclosure.Complex.IsNear (analytic s N M)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
  dsimp only
  rw [← value_eq tn td N M hn hd order]
  have h := fixedValue_sound tn td N M (dyadic W) (by unfold dyadic; positivity)
  exact ⟨Fx.toEncl_encloses h.1, Fx.toEncl_encloses h.2⟩

end Buthe.StageTwo.HighEndpoint.EMTail
