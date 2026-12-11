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

/-! ### Paired rising factors

Combine two adjacent factors before multiplying the growing rising product.
The three rational constants are shared across the whole correction.
This keeps rational normalization, while halving the large complex products. -/

namespace Paired

private def pairFactor (inv2 offset slope : Rat) (k : Nat) : Pair :=
  (4*(k : Rat)^2*inv2-offset, (k : Rat)*slope)

private theorem pairFactor_eq (t : Rat) (N k : Nat) (hk : 0 < k) :
    pairFactor (1/(N : Rat)^2) ((1/4+t^2)/(N : Rat)^2)
      (4*t/(N : Rat)^2) k =
      times (factor t N (2*k-1)) (factor t N (2*k)) := by
  have index : ((2*k-1 : Nat) : Rat) = 2*(k : Rat)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  apply Prod.ext <;> simp [pairFactor, times, factor, index, div_eq_mul_inv] <;> ring

private theorem times_assoc (a b c : Pair) :
    times (times a b) c = times a (times b c) := by
  apply Prod.ext <;> simp only [times] <;> ring

private def sumFrom (inv2 offset slope : Rat) (k : Nat) (p : Pair) : List Entry → Pair
  | [] => (0,0)
  | b :: bs =>
    let next := times p (pairFactor inv2 offset slope k)
    plus (scale (b.value / (2*k).factorial) p) (sumFrom inv2 offset slope (k+1) next bs)

private theorem sumFrom_eq (t : Rat) (N k : Nat) (p : Pair) (bs : List Entry) (hk : 0 < k) :
    sumFrom (1/(N : Rat)^2) ((1/4+t^2)/(N : Rat)^2) (4*t/(N : Rat)^2) k p bs =
      EMTail.sumFrom t N k p bs := by
  induction bs generalizing k p with
  | nil => rfl
  | cons b bs ih =>
    simp only [sumFrom, EMTail.sumFrom]
    rw [ih (k+1) _ (by omega), pairFactor_eq t N k hk, times_assoc]

/-- Exact EM multiplier with one complex product per pair of rising factors. -/
def value (tn td N M : Nat) : Pair :=
  let t : Rat := (tn : Rat)/td
  let inv2 := 1/(N : Rat)^2
  let d := td*td+4*(tn*tn)
  let quotient : Pair :=
    (-((2*N*(td*td) : Nat) : Rat)/d, -((4*N*(tn*td) : Nat) : Rat)/d)
  plus (plus quotient (1/2,0))
    (sumFrom inv2 ((1/4+t^2)*inv2) (4*t*inv2) 1 (factor t N 0) (table.take M))

theorem value_eq (tn td N M : Nat) : value tn td N M = EMTail.value tn td N M := by
  simp only [value, EMTail.value, mul_one_div]
  rw [sumFrom_eq ((tn : Rat)/td) N 1 _ _ (by decide)]

end Paired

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

/-- Same exact enclosure as `projected`, evaluated with paired rising factors. -/
def pairedProjected (tn td N M W : Nat) : Encl × Encl :=
  let v := Paired.value tn td N M
  (asEncl W v.1, asEncl W v.2)

theorem pairedProjected_eq (tn td N M W : Nat) :
    pairedProjected tn td N M W = projected tn td N M W := by
  simp only [pairedProjected, projected, Paired.value_eq]

theorem checked (tn td N M W : Nat) (x y : Encl) (hn : 0 < tn) (hd : 0 < td)
    (order : M ≤ table.length) (ok : projected tn td N M W = (x,y)) :
    let s := 1/2+I*(sfrac false tn td : ℝ)
    Enclosure.Complex.IsNear (analytic s N M)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
  dsimp only
  rw [← value_eq tn td N M hn hd order]
  exact ⟨asEncl_sound W _, asEncl_sound W _⟩

theorem pairedChecked (tn td N M W : Nat) (x y : Encl) (hn : 0 < tn) (hd : 0 < td)
    (order : M ≤ table.length) (ok : pairedProjected tn td N M W = (x,y)) :
    let s := 1/2+I*(sfrac false tn td : ℝ)
    Enclosure.Complex.IsNear (analytic s N M)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  exact checked tn td N M W x y hn hd order ((pairedProjected_eq tn td N M W).symm.trans ok)

#print axioms Paired.value_eq
#print axioms pairedChecked

end Buthe.StageTwo.HighEndpoint.EMTail
