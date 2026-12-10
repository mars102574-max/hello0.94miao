import FastArith
import Buthe.StageTwo.BandPacket
import Buthe.StageTwo.HighEndpoint
import Buthe.StageTwo.EMTail
import Buthe.StageTwo.BatchReplay

namespace Buthe.StageTwo.FastStage2

set_option maxRecDepth 8192
open Complex Finset Native Enclosure DirichletInterpolation SharedBand HighEndpoint ZetaWindow

/-! ### Kronecker Signed Fixed-Point Dot Product -/

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

theorem listSumInt_eq_sum (xs : List Int) :
    listSumInt xs = ∑ i ∈ range xs.length, xs.getD i 0 := by
  induction xs with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [listSumInt, List.length_cons, sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih, add_comm]

/-- Evaluate `∑ i < K, c_i * w_i` on dyadic grid using 3 Kronecker `Nat.mul`s. -/
@[inline] def kronDotEval (bits S K Bc Bw : Nat)
    (cShiftPacked cAbsPacked cRadPacked : Nat) (cSum : Int)
    (wShiftRev wAbsPlusRadRev wRadRev : Nat) (wSum : Int) : Fx :=
  let shift := (K - 1) * S
  let mask := (1 <<< S) - 1
  let rawNat := ((cShiftPacked * wShiftRev) >>> shift) &&& mask
  let exactDot : Int := (rawNat : Int) - (Bc : Int) * wSum - (Bw : Int) * cSum -
    (K : Int) * (Bc : Int) * (Bw : Int)
  let err1 := ((cAbsPacked * wRadRev) >>> shift) &&& mask
  let err2 := ((cRadPacked * wAbsPlusRadRev) >>> shift) &&& mask
  let cOut := exactDot >>> bits
  let rOut := ((err1 + err2) >>> bits) + 2
  ⟨cOut, rOut, (cOut.natAbs >>> bits) + 1⟩

theorem kronDotEval_encloses {bits S K Bc Bw : Nat}
    {cs ws : List Fx} {f g : Nat → ℝ}
    (hK : 0 < K) (hcLen : cs.length = K) (hwLen : ws.length = K)
    (hFit : K * ((2 * Bc) * (2 * Bw)) ≤ 2 ^ S)
    (hcShift : ∀ i < K, 0 ≤ (cs.getD i Fx.zero).c + (Bc : Int) ∧
      ((cs.getD i Fx.zero).c + (Bc : Int)).toNat < 2 * Bc)
    (hcAbs : ∀ i < K, (cs.getD i Fx.zero).c.natAbs < 2 * Bc)
    (hcRad : ∀ i < K, (cs.getD i Fx.zero).r < 2 * Bc)
    (hwShift : ∀ i < K, 0 ≤ (ws.getD i Fx.zero).c + (Bw : Int) ∧
      ((ws.getD i Fx.zero).c + (Bw : Int)).toNat < 2 * Bw)
    (hwAbsRad : ∀ i < K, (ws.getD i Fx.zero).c.natAbs + (ws.getD i Fx.zero).r < 2 * Bw)
    (hcs : ∀ i < K, (cs.getD i Fx.zero).Encloses (2^bits : Nat) (f i))
    (hws : ∀ i < K, (ws.getD i Fx.zero).Encloses (2^bits : Nat) (g i)) :
    let cShiftL := cs.map (fun x => (x.c + (Bc : Int)).toNat)
    let cAbsL := cs.map (fun x => x.c.natAbs)
    let cRadL := cs.map (fun x => x.r)
    let cSum := listSumInt (cs.map (fun x => x.c))
    let wShiftL := ws.map (fun w => (w.c + (Bw : Int)).toNat)
    let wAbsRadL := ws.map (fun w => w.c.natAbs + w.r)
    let wRadL := ws.map (fun w => w.r)
    let wSum := listSumInt (ws.map (fun w => w.c))
    (kronDotEval bits S K Bc Bw
      (packNat S cShiftL) (packNat S cAbsL) (packNat S cRadL) cSum
      (packNat S wShiftL.reverse) (packNat S wAbsRadL.reverse) (packNat S wRadL.reverse) wSum).Encloses
      (2^bits : Nat) (∑ i ∈ range K, f i * g i) := by
  dsimp only
  set cShiftL := cs.map (fun x => (x.c + (Bc : Int)).toNat)
  set cAbsL := cs.map (fun x => x.c.natAbs)
  set cRadL := cs.map (fun x => x.r)
  set cSum := listSumInt (cs.map (fun x => x.c))
  set wShiftL := ws.map (fun w => (w.c + (Bw : Int)).toNat)
  set wAbsRadL := ws.map (fun w => w.c.natAbs + w.r)
  set wRadL := ws.map (fun w => w.r)
  set wSum := listSumInt (ws.map (fun w => w.c))
  have get_map_cs {α} [Inhabited α] (fn : Fx → α) (d : α) (i : Nat) (hi : i < K) :
      (cs.map fn).getD i d = fn (cs.getD i Fx.zero) := by
    have h1 : i < cs.length := hcLen.symm ▸ hi
    have h2 : i < (cs.map fn).length := by simp [h1]
    rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h1, List.getElem_map]
  have get_map_ws {α} [Inhabited α] (fn : Fx → α) (d : α) (i : Nat) (hi : i < K) :
      (ws.map fn).getD i d = fn (ws.getD i Fx.zero) := by
    have h1 : i < ws.length := hwLen.symm ▸ hi
    have h2 : i < (ws.map fn).length := by simp [h1]
    rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h1, List.getElem_map]
  have hraw : ((packNat S cShiftL * packNat S wShiftL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, ((cs.getD i Fx.zero).c + (Bc : Int)).toNat * ((ws.getD i Fx.zero).c + (Bw : Int)).toNat := by
    rw [kronNat_eq_of_bounds S K (2 * Bc) (2 * Bw) cShiftL wShiftL hK (by simp [cShiftL, hcLen])
      (by simp [wShiftL, hwLen])
      (fun i hi => by rw [get_map_cs _ _ i hi]; exact (hcShift i hi).2)
      (fun i hi => by rw [get_map_ws _ _ i hi]; exact (hwShift i hi).2) hFit]
    apply Finset.sum_congr rfl; intro i hi
    have hiK := mem_range.mp hi
    rw [get_map_cs _ _ i hiK, get_map_ws _ _ i hiK]
  have herr1 : ((packNat S cAbsL * packNat S wRadL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, (cs.getD i Fx.zero).c.natAbs * (ws.getD i Fx.zero).r := by
    rw [kronNat_eq_of_bounds S K (2 * Bc) (2 * Bw) cAbsL wRadL hK (by simp [cAbsL, hcLen])
      (by simp [wRadL, hwLen])
      (fun i hi => by rw [get_map_cs _ _ i hi]; exact hcAbs i hi)
      (fun i hi => by rw [get_map_ws _ _ i hi]; have := hwAbsRad i hi; omega) hFit]
    apply Finset.sum_congr rfl; intro i hi
    have hiK := mem_range.mp hi
    rw [get_map_cs _ _ i hiK, get_map_ws _ _ i hiK]
  have herr2 : ((packNat S cRadL * packNat S wAbsRadL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) =
      ∑ i ∈ range K, (cs.getD i Fx.zero).r * ((ws.getD i Fx.zero).c.natAbs + (ws.getD i Fx.zero).r) := by
    rw [kronNat_eq_of_bounds S K (2 * Bc) (2 * Bw) cRadL wAbsRadL hK (by simp [cRadL, hcLen])
      (by simp [wAbsRadL, hwLen])
      (fun i hi => by rw [get_map_cs _ _ i hi]; exact hcRad i hi)
      (fun i hi => by rw [get_map_ws _ _ i hi]; exact hwAbsRad i hi) hFit]
    apply Finset.sum_congr rfl; intro i hi
    have hiK := mem_range.mp hi
    rw [get_map_cs _ _ i hiK, get_map_ws _ _ i hiK]
  have hcSumEq : cSum = ∑ i ∈ range K, (cs.getD i Fx.zero).c := by
    change listSumInt (cs.map _) = _
    rw [listSumInt_eq_sum, List.length_map, hcLen]
    apply Finset.sum_congr rfl; intro i hi
    exact get_map_cs _ _ i (mem_range.mp hi)
  have hwSumEq : wSum = ∑ i ∈ range K, (ws.getD i Fx.zero).c := by
    change listSumInt (ws.map _) = _
    rw [listSumInt_eq_sum, List.length_map, hwLen]
    apply Finset.sum_congr rfl; intro i hi
    exact get_map_ws _ _ i (mem_range.mp hi)
  have hexact : ((((packNat S cShiftL * packNat S wShiftL.reverse) >>> ((K - 1) * S)) &&& ((1 <<< S) - 1) : Nat) : Int) -
      (Bc : Int) * wSum - (Bw : Int) * cSum - (K : Int) * (Bc : Int) * (Bw : Int) =
      ∑ i ∈ range K, (cs.getD i Fx.zero).c * (ws.getD i Fx.zero).c := by
    rw [hraw, hcSumEq, hwSumEq, Nat.cast_sum]
    have hterm : ∀ i ∈ range K,
        ((((cs.getD i Fx.zero).c + (Bc : Int)).toNat * ((ws.getD i Fx.zero).c + (Bw : Int)).toNat : Nat) : Int) =
        (cs.getD i Fx.zero).c * (ws.getD i Fx.zero).c + (Bc : Int) * (ws.getD i Fx.zero).c +
        (Bw : Int) * (cs.getD i Fx.zero).c + (Bc : Int) * (Bw : Int) := by
      intro i hi
      have hiK := mem_range.mp hi
      rw [Nat.cast_mul, Int.toNat_of_nonneg (hcShift i hiK).1, Int.toNat_of_nonneg (hwShift i hiK).1]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  unfold kronDotEval
  dsimp only
  rw [hexact, herr1, herr2]
  set E := (∑ i ∈ range K, (cs.getD i Fx.zero).c.natAbs * (ws.getD i Fx.zero).r) +
      ∑ i ∈ range K, (cs.getD i Fx.zero).r * ((ws.getD i Fx.zero).c.natAbs + (ws.getD i Fx.zero).r)
  set D := ∑ i ∈ range K, (cs.getD i Fx.zero).c * (ws.getD i Fx.zero).c
  have hQR : (0 : ℝ) < (2^bits : Nat) := by exact_mod_cast (Nat.two_pow_pos bits)
  have hdiff : |(∑ i ∈ range K, f i * g i) - (D : ℝ) / (2^bits : Nat) / (2^bits : Nat)| ≤ (E : ℝ) / (2^bits : Nat) / (2^bits : Nat) := by
    have hD : (D : ℝ) / (2^bits : Nat) / (2^bits : Nat) =
        ∑ i ∈ range K, ((cs.getD i Fx.zero).c : ℝ) / (2^bits : Nat) * (((ws.getD i Fx.zero).c : ℝ) / (2^bits : Nat)) := by
      simp only [D, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    have hE : (E : ℝ) / (2^bits : Nat) / (2^bits : Nat) =
        ∑ i ∈ range K, (|((cs.getD i Fx.zero).c : ℝ) / (2^bits : Nat)| * (((ws.getD i Fx.zero).r : ℝ) / (2^bits : Nat)) +
          |((ws.getD i Fx.zero).c : ℝ) / (2^bits : Nat)| * (((cs.getD i Fx.zero).r : ℝ) / (2^bits : Nat)) +
          (((cs.getD i Fx.zero).r : ℝ) / (2^bits : Nat)) * (((ws.getD i Fx.zero).r : ℝ) / (2^bits : Nat))) := by
      simp only [E, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      simp only [Nat.cast_natAbs, Int.cast_abs, abs_div, abs_of_pos hQR]
      ring
    rw [hD, hE, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
    have hiK := mem_range.mp hi
    exact Enclosure.abs_mul_sub (hcs i hiK).1 (hws i hiK).1
  have hround : |(D : ℝ) / (2^bits : Nat) / (2^bits : Nat) - ((D >>> bits : Int) : ℝ) / (2^bits : Nat)| ≤ 1 / (2^bits : Nat) := by
    rw [Int.shiftRight_eq_div_pow]
    exact Fx.floor_grid_err D (Nat.two_pow_pos bits)
  have hEbound : (E : ℝ) / (2^bits : Nat) ≤ ((E >>> bits : Nat) : ℝ) + 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Fx.natDiv_bound E (Nat.two_pow_pos bits)
  refine ⟨?_, ?_⟩
  · calc |(∑ i ∈ range K, f i * g i) - ((D >>> bits : Int) : ℝ) / (2^bits : Nat)|
        ≤ |(∑ i ∈ range K, f i * g i) - (D : ℝ) / (2^bits : Nat) / (2^bits : Nat)| +
          |(D : ℝ) / (2^bits : Nat) / (2^bits : Nat) - ((D >>> bits : Int) : ℝ) / (2^bits : Nat)| := abs_sub_le _ _ _
      _ ≤ (E : ℝ) / (2^bits : Nat) / (2^bits : Nat) + 1 / (2^bits : Nat) := add_le_add hdiff hround
      _ ≤ (((E >>> bits : Nat) : ℝ) + 1) / (2^bits : Nat) + 1 / (2^bits : Nat) := by
          gcongr
      _ = (((E >>> bits + 2 : Nat) : ℝ)) / (2^bits : Nat) := by push_cast; ring
  · change (D >>> bits).natAbs ≤ (((D >>> bits).natAbs >>> bits) + 1) * (2^bits : Nat)
    simpa only [Nat.shiftRight_eq_div_pow] using
      (Fx.le_div_add_one_mul (D >>> bits).natAbs (b := 2^bits) (Nat.two_pow_pos bits))



structure CoeffVector where
  shifted : Nat
  absolute : Nat
  radius : Nat
  sum : Int
  deriving Repr

structure WeightVector where
  shifted : Nat
  absoluteRadius : Nat
  radius : Nat
  sum : Int
  deriving Repr

def packCoeff (stride bound : Nat) (xs : List Fx) : CoeffVector :=
  ⟨packNat stride (xs.map fun x => (x.c + (bound : Int)).toNat),
   packNat stride (xs.map fun x => x.c.natAbs), packNat stride (xs.map (·.r)),
   listSumInt (xs.map (·.c))⟩

def packWeight (stride bound : Nat) (ws : List Fx) : WeightVector :=
  ⟨packNat stride ((ws.map fun x => (x.c + (bound : Int)).toNat).reverse),
   packNat stride ((ws.map fun x => x.c.natAbs + x.r).reverse),
   packNat stride ((ws.map (·.r)).reverse), listSumInt (ws.map (·.c))⟩

def fits (B : Nat) (xs : List Fx) : Bool :=
  xs.all fun x => decide (x.c.natAbs + x.r < B)

private theorem fits_get {B : Nat} {xs : List Fx} (h : fits B xs = true) {i : Nat}
    (hi : i < xs.length) : (xs.getD i Fx.zero).c.natAbs + (xs.getD i Fx.zero).r < B := by
  rw [List.getD_eq_getElem _ _ hi]
  exact of_decide_eq_true ((List.all_eq_true.mp h) _ (List.getElem_mem hi))

private theorem biased {v : Int} {B : Nat} (h : v.natAbs < B) :
    0 ≤ v + (B : Int) ∧ (v + (B : Int)).toNat < 2*B := by omega

def packedDot (bits stride K B : Nat) (a : CoeffVector) (b : WeightVector) : Fx :=
  kronDotEval bits stride K B B a.shifted a.absolute a.radius a.sum
    b.shifted b.absoluteRadius b.radius b.sum

theorem packedDot_sound {bits stride K B : Nat} {xs ws : List Fx} {f g : Nat → ℝ}
    (hk : 0 < K) (xl : xs.length = K) (wl : ws.length = K)
    (room : K * ((2*B)*(2*B)) ≤ 2^stride)
    (xf : fits B xs = true) (wf : fits B ws = true)
    (xc : ∀ i < K, (xs.getD i Fx.zero).Encloses (2^bits) (f i))
    (wc : ∀ i < K, (ws.getD i Fx.zero).Encloses (2^bits) (g i)) :
    (packedDot bits stride K B (packCoeff stride B xs) (packWeight stride B ws)).Encloses
      (2^bits) (∑ i ∈ range K, f i * g i) := by
  apply kronDotEval_encloses hk xl wl room
  · intro i hi
    exact biased (by have := fits_get xf (xl ▸ hi); omega)
  · intro i hi; have := fits_get xf (xl ▸ hi); omega
  · intro i hi; have := fits_get xf (xl ▸ hi); omega
  · intro i hi
    exact biased (by have := fits_get wf (wl ▸ hi); omega)
  · intro i hi; have := fits_get wf (wl ▸ hi); omega
  · exact xc
  · exact wc

end Buthe.StageTwo.FastStage2
