import Lean
import Native.RiemannSiegel

namespace Buthe.StageTwo.FastStage2

open Native Enclosure Finset

/-! ### 128-bit Fixed-Point Grid and Fast 7-Term Trig Table -/

abbrev W128 : Nat := 2^126
abbrev Q128 : Nat := 2^128

theorem q128_pos : 0 < Q128 := by decide
theorem dyadic_W128 : dyadic W128 = Q128 := by decide

open Lean Meta Elab Term in
elab "fast_halfPi128%" : term => do
  let some v := (Fx.ofEncl Q128 piEncl).map (Fx.divNat 2) | throwError "invalid halfPi128"
  return mkAppN (mkConst ``Fx.mk) #[toExpr v.c, mkNatLit v.r, mkNatLit v.m]

open Lean Meta Elab Term in
elab "fast_logPi128%" : term => do
  let some v := (Native.log piEncl W128).bind (Fx.ofEncl Q128) | throwError "invalid logPi128"
  return mkAppN (mkConst ``Fx.mk) #[toExpr v.c, mkNatLit v.r, mkNatLit v.m]

def halfPi128 : Fx := fast_halfPi128%
def logPi128 : Fx := fast_logPi128%

set_option maxHeartbeats 0 in
theorem halfPi128_encloses : halfPi128.Encloses Q128 (Real.pi / 2) := by
  have h : (Fx.ofEncl (dyadic W128) piEncl).map (Fx.divNat 2) = some halfPi128 := by
    with_unfolding_all rfl
  have h2 := halfPi_encloses (W := W128) h
  simpa [dyadic_W128] using h2

set_option maxHeartbeats 0 in
theorem logPi128_encloses : logPi128.Encloses Q128 (Real.log Real.pi) := by
  have h : (Native.log piEncl W128).bind (Fx.ofEncl Q128) = some logPi128 := by
    with_unfolding_all rfl
  obtain ⟨e, he, hf⟩ := Option.bind_eq_some_iff.mp h
  exact Fx.ofEncl_encloses q128_pos (log_encloses piEncl_encloses he) hf

open Lean Meta Elab Term in
elab "fast_angles128%" : term => do
  let q := Q128
  let some h := (Fx.ofEncl q piEncl).map (Fx.divNat 2) | throwError "invalid pi enclosure"
  let fx (v : Fx) := mkAppN (mkConst ``Fx.mk) #[toExpr v.c, mkNatLit v.r, mkNatLit v.m]
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Fx) (mkConst ``Fx)
  let vals ← (Fx.trigTable q h).toList.mapM fun v => do
    match v with
    | none => throwError "missing rotation-table entry"
    | some (c, s) => mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fx c, fx s]]
  mkArrayLit (mkApp (mkConst ``Option [.zero]) pair) vals

def angles128 : Array (Option (Fx × Fx)) := fast_angles128%

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem angles128_valid : Fx.TableValid Q128 angles128 := by
  have eq : angles128 = Fx.trigTable Q128 halfPi128 := by with_unfolding_all rfl
  exact eq ▸ Fx.trigTable_valid q128_pos halfPi128_encloses

/-- 7-term table-assisted trig at 128-bit precision: (1/128)^14/14! < 2^-133 << 2^-128. -/
def nearTable7 (Q : Nat) (tbl : Array (Option (Fx × Fx))) (Y : Fx) : Option (Fx × Fx) :=
  let j := Fx.tableIndex Q Y
  (Fx.trigAt tbl j).bind fun a =>
    (Fx.taylorPair Q Fx.tableScale 7
      (Fx.tighten Q (Fx.sub Y (Fx.ofRat (decide (j < 0)) j.natAbs Fx.tableScale Q)))).map
      (Fx.rotate Q a)

theorem nearTable7_encloses {Q : ℕ} (hQ : 0 < Q) {tbl : Array (Option (Fx × Fx))}
    (hT : Fx.TableValid Q tbl) {Y : Fx} {y : ℝ} {cs : Fx × Fx} (hY : Y.Encloses Q y)
    (h : nearTable7 Q tbl Y = some cs) :
    cs.1.Encloses Q (Real.cos y) ∧ cs.2.Encloses Q (Real.sin y) := by
  simp only [nearTable7, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  set j := Fx.tableIndex Q Y
  have hJ := Fx.ofRat_encloses hQ Fx.tableScale_pos (decide (j < 0)) (a := j.natAbs)
  rw [Fx.sfrac_sign_natAbs] at hJ
  have hR := Fx.tighten_encloses hQ (Fx.sub_encloses hY hJ)
  have := Fx.rotate_encloses hQ (Fx.trigAt_spec hT ha) (Fx.taylorPair_encloses hR hb)
  rwa [add_sub_cancel] at this

def cosSin128 (X : Fx) : Option (Fx × Fx) :=
  Fx.reduce Q128 halfPi128 (nearTable7 Q128 angles128) X

theorem cosSin128_encloses {X : Fx} {x : ℝ} {cs : Fx × Fx}
    (hX : X.Encloses Q128 x) (h : cosSin128 X = some cs) :
    cs.1.Encloses Q128 (Real.cos x) ∧ cs.2.Encloses Q128 (Real.sin x) :=
  Fx.reduce_encloses q128_pos halfPi128_encloses
    (fun _ _ _ hY hy => nearTable7_encloses q128_pos angles128_valid hY hy) hX h

/-- Fast linear rotation by a tiny angle |δ| ≤ 2^-64 without calling cosSin128. -/
def deltaRotate128 (cs : Fx × Fx) (delta : Fx) : Option (Fx × Fx) :=
  (Fx.taylorPair Q128 (2^64) 1 delta).map (Fx.rotate Q128 cs)

theorem deltaRotate128_encloses {cs res : Fx × Fx} {delta : Fx} {a d : ℝ}
    (hcs : cs.1.Encloses Q128 (Real.cos a) ∧ cs.2.Encloses Q128 (Real.sin a))
    (hd : delta.Encloses Q128 d) (h : deltaRotate128 cs delta = some res) :
    res.1.Encloses Q128 (Real.cos (a + d)) ∧ res.2.Encloses Q128 (Real.sin (a + d)) := by
  simp only [deltaRotate128, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact Fx.rotate_encloses q128_pos hcs (Fx.taylorPair_encloses hd ht)

/-- Shift-based multiplication on Q128 = 2^128. -/
@[inline] def mulS128 (a b : Fx) : Fx :=
  ⟨(a.c * b.c) >>> 128,
    ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) >>> 128) + 2, a.m * b.m⟩

theorem mulS128_eq (a b : Fx) : mulS128 a b = Fx.mulExact Q128 a b := by
  simp only [mulS128, Q128, Fx.mulExact, Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.cast_pow, Nat.cast_ofNat]

theorem mulS128_encloses {a b : Fx} {x y : ℝ}
    (ha : a.Encloses Q128 x) (hb : b.Encloses Q128 y) :
    (mulS128 a b).Encloses Q128 (x * y) := by
  rw [mulS128_eq]
  exact Fx.mulExact_encloses q128_pos ha hb

/-! ### Kronecker Packed Nat.mul Dot Product -/

def packNat (S : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + (packNat S as <<< S)

theorem packNat_eq_sum (S : Nat) (as : List Nat) :
    packNat S as = ∑ i ∈ range as.length, as.getD i 0 * (2 ^ S) ^ i := by
  induction as with
  | nil => simp [packNat]
  | cons a as ih =>
    simp only [packNat, List.length_cons, sum_range_succ', List.getD_cons_zero, pow_zero, mul_one,
      List.getD_cons_succ, Nat.shiftLeft_eq, ih]
    rw [Finset.sum_mul, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, mul_assoc]

private theorem sum_geom_lt (B n : Nat) (hB : 1 ≤ B) :
    ∑ m ∈ range n, (B - 1) * B ^ m < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have hmul : (B - 1) * B ^ n + B ^ n = B ^ n * B := by
      have : (B - 1) + 1 = B := by omega
      calc (B - 1) * B ^ n + B ^ n = ((B - 1) + 1) * B ^ n := by ring
        _ = B * B ^ n := by rw [this]
        _ = B ^ n * B := Nat.mul_comm _ _
    omega

/-- Core Kronecker identity: ONE `Nat.mul` computes the exact inner product of two Nat lists. -/
theorem kronNat_eq (S K : Nat) (as bs : List Nat)
    (hK : 0 < K) (haLen : as.length = K) (hbLen : bs.length = K)
    (hBound : ∀ m < 2 * K, (∑ i ∈ range K, ∑ j ∈ range K,
      if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0) < 2 ^ S) :
    ((packNat S as * packNat S bs.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, as.getD i 0 * bs.getD i 0 := by
  let B := 2 ^ S
  have hBpos : 0 < B := by positivity
  have hB1 : 1 ≤ B := hBpos
  have hrev_len : bs.reverse.length = K := by rw [List.length_reverse, hbLen]
  have hrev_get : ∀ j ∈ range K, bs.reverse.getD j 0 = bs.getD (K - 1 - j) 0 := by
    intro j hj
    have hjK : j < K := mem_range.mp hj
    have hjr : j < bs.reverse.length := hrev_len.symm ▸ hjK
    have hjb : K - 1 - j < bs.length := by omega
    rw [List.getD_eq_getElem _ _ hjr, List.getD_eq_getElem _ _ hjb, List.getElem_reverse]
    congr 1
    omega
  have hP : packNat S as = ∑ i ∈ range K, as.getD i 0 * B ^ i := by
    rw [packNat_eq_sum, haLen]
  have hQ : packNat S bs.reverse = ∑ j ∈ range K, bs.getD (K - 1 - j) 0 * B ^ j := by
    rw [packNat_eq_sum, hrev_len]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hrev_get j hj]
  let c (m : Nat) : Nat :=
    ∑ i ∈ range K, ∑ j ∈ range K, if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0
  have hprod : packNat S as * packNat S bs.reverse = ∑ m ∈ range (2 * K), c m * B ^ m := by
    rw [hP, hQ, Finset.sum_mul_sum]
    have h1 : ∀ i ∈ range K, ∀ j ∈ range K,
        (as.getD i 0 * B ^ i) * (bs.getD (K - 1 - j) 0 * B ^ j) =
        ∑ m ∈ range (2 * K), (if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0) * B ^ m := by
      intro i hi j hj
      have hij : i + j ∈ range (2 * K) := mem_range.mpr (by have := mem_range.mp hi; have := mem_range.mp hj; omega)
      rw [Finset.sum_eq_single (i + j)]
      · simp [pow_add]; ring
      · intro m _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hij hnot
    calc ∑ i ∈ range K, ∑ j ∈ range K, (as.getD i 0 * B ^ i) * (bs.getD (K - 1 - j) 0 * B ^ j)
        = ∑ i ∈ range K, ∑ j ∈ range K, ∑ m ∈ range (2 * K),
            (if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0) * B ^ m := by
          apply Finset.sum_congr rfl; intro i hi
          apply Finset.sum_congr rfl; intro j hj
          exact h1 i hi j hj
      _ = ∑ m ∈ range (2 * K), ∑ i ∈ range K, ∑ j ∈ range K,
            (if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0) * B ^ m := by
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ m ∈ range (2 * K), c m * B ^ m := by
          apply Finset.sum_congr rfl; intro m _
          simp only [c, Finset.sum_mul]
  have hsplit : ∑ m ∈ range (2 * K), c m * B ^ m =
      (∑ m ∈ range (K - 1), c m * B ^ m) + c (K - 1) * B ^ (K - 1) +
      (∑ t ∈ range K, c (K + t) * B ^ t) * B ^ K := by
    have h2K : 2 * K = K + K := by omega
    rw [h2K, Finset.sum_range_add, show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
    simp only [show K - 1 + 1 = K by omega]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [pow_add, mul_assoc, mul_comm (B ^ K) (B ^ t), ← mul_assoc]
  have hL : ∑ m ∈ range (K - 1), c m * B ^ m < B ^ (K - 1) := by
    have hle : ∑ m ∈ range (K - 1), c m * B ^ m ≤ ∑ m ∈ range (K - 1), (B - 1) * B ^ m := by
      apply Finset.sum_le_sum
      intro m hm
      have hm2 : m < 2 * K := by have := mem_range.mp hm; omega
      have hcm : c m ≤ B - 1 := Nat.le_sub_one_of_lt (hBound m hm2)
      exact Nat.mul_le_mul_right _ hcm
    exact lt_of_le_of_lt hle (sum_geom_lt B (K - 1) hB1)
  have hM : c (K - 1) < B := hBound (K - 1) (by omega)
  have hcMid : c (K - 1) = ∑ i ∈ range K, as.getD i 0 * bs.getD i 0 := by
    dsimp only [c]
    apply Finset.sum_congr rfl
    intro i hi
    have hiK : i < K := mem_range.mp hi
    rw [Finset.sum_eq_single (K - 1 - i)]
    · have h1 : i + (K - 1 - i) = K - 1 := by omega
      have h2 : K - 1 - (K - 1 - i) = i := by omega
      simp [h1, h2]
    · intro j _ hne
      have : i + j ≠ K - 1 := by omega
      simp [this]
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot
  have hshift : ((packNat S as * packNat S bs.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ((packNat S as * packNat S bs.reverse) / B ^ (K - 1)) % B := by
    rw [Nat.shiftRight_eq_div_pow, show (1 <<< S) - 1 = 2 ^ S - 1 by simp [Nat.shiftLeft_eq],
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [B, ← Nat.pow_mul, Nat.mul_comm S (K - 1)]
  rw [hshift, hprod, hsplit]
  set L := ∑ m ∈ range (K - 1), c m * B ^ m
  set U := ∑ t ∈ range K, c (K + t) * B ^ t
  have hBK : B ^ K = B * B ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hdiv : (L + c (K - 1) * B ^ (K - 1) + U * B ^ K) / B ^ (K - 1) = c (K - 1) + U * B := by
    rw [hBK, show L + c (K - 1) * B ^ (K - 1) + U * (B * B ^ (K - 1)) =
        L + (c (K - 1) + U * B) * B ^ (K - 1) by ring]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hL, Nat.zero_add]
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hM, hcMid]

/-- Convenient sufficient condition for `kronNat_eq`: elementwise bounds. -/
theorem kronNat_eq_of_bounds (S K A B : Nat) (as bs : List Nat)
    (hK : 0 < K) (haLen : as.length = K) (hbLen : bs.length = K)
    (hA : ∀ i < K, as.getD i 0 < A) (hB : ∀ i < K, bs.getD i 0 < B)
    (hFit : K * (A * B) ≤ 2 ^ S) :
    ((packNat S as * packNat S bs.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, as.getD i 0 * bs.getD i 0 := by
  apply kronNat_eq S K as bs hK haLen hbLen
  intro m _
  have h1 : ∀ i ∈ range K, (∑ j ∈ range K,
      if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0) < A * B := by
    intro i hi
    have hiK : i < K := mem_range.mp hi
    by_cases hjm : i ≤ m ∧ m - i < K
    · rw [Finset.sum_eq_single (m - i)]
      · have heq : i + (m - i) = m := by omega
        simp only [heq, ite_true]
        have ha := hA i hiK
        have hb := hB (K - 1 - (m - i)) (by omega)
        exact Nat.mul_lt_mul_of_lt_of_lt ha hb
      · intro j _ hne
        have : i + j ≠ m := by omega
        simp [this]
      · intro hnot; exact absurd (mem_range.mpr hjm.2) hnot
    · have hzero : ∑ j ∈ range K, (if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjK := mem_range.mp hj
        have : i + j ≠ m := by omega
        simp [this]
      rw [hzero]
      have ha0 : 0 < A := Nat.pos_of_ne_zero (by intro h0; have := hA 0 hK; omega)
      have hb0 : 0 < B := Nat.pos_of_ne_zero (by intro h0; have := hB 0 hK; omega)
      exact Nat.mul_pos ha0 hb0
  have hsum : (∑ i ∈ range K, ∑ j ∈ range K,
      if i + j = m then as.getD i 0 * bs.getD (K - 1 - j) 0 else 0) < ∑ _i ∈ range K, (A * B) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK.ne') h1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  exact lt_of_lt_of_le hsum hFit

#print axioms cosSin128_encloses
#print axioms deltaRotate128_encloses
#print axioms kronNat_eq_of_bounds

end Buthe.StageTwo.FastStage2
