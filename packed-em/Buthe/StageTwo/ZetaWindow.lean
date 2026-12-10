import Buthe.Spec
import Buthe.StageTwo.Brackets
import Mathlib.Data.List.Flatten
import Mathlib.NumberTheory.LSeries.ZetaZeros

namespace Buthe.StageTwo.ZetaWindow

open Complex Set Filter
open scoped Topology

/-- A Q80 endpoint as an exact rational. -/
def q80 (n : ℕ) : ℚ := (n : ℚ) / 2^80

theorem q80_mono : StrictMono q80 := by
  intro a b hab
  unfold q80
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hab)

/-- Positive-strip ζ zeros, with the left endpoint excluded and the right
    endpoint included. Real endpoints also allow Gram boundaries. -/
def IsZero (lo hi : ℝ) (z : ℂ) : Prop :=
  0 < z.re ∧ z.re < 1 ∧ lo < z.im ∧ z.im ≤ hi ∧ riemannZeta z = 0

theorem IsZero.mono {lo hi lo' hi' : ℝ} {z : ℂ} (hz : IsZero lo hi z)
    (hl : lo' ≤ lo) (hr : hi ≤ hi') : IsZero lo' hi' z :=
  ⟨hz.1, hz.2.1, hl.trans_lt hz.2.2.1, hz.2.2.2.1.trans hr, hz.2.2.2.2⟩

/-- A single-point certificate retains the exact coordinates and the
    classical complex ζ equality. -/
def HasZero (b : Bracket) : Prop :=
  ∃ z : ℂ, z.re = 1/2 ∧ (q80 b.lo : ℝ) < z.im ∧ z.im < (q80 b.hi : ℝ) ∧ riemannZeta z = 0

private def InBracket (b : Bracket) (z : ℂ) : Prop :=
  (q80 b.lo : ℝ) ≤ z.im ∧ z.im ≤ (q80 b.hi : ℝ)

private theorem band_finite (lo hi : ℝ) : {z | IsZero lo hi z}.Finite := by
  have compact := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := lo) (b := hi))
  refine compact.inter_riemannZetaZeros_finite.subset ?_
  rintro z ⟨h0, h1, hl, hr, hz⟩
  exact ⟨⟨⟨h0.le, h1.le⟩, ⟨hl.le, hr⟩⟩, mem_riemannZetaZeros.mpr hz⟩

private theorem order_finite {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have connected : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp) 1
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected connected.isPreconnected
    (x := 2) (by simp) (by simpa using hz) ?_
  have hz2 : riemannZeta (2 : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num)
  exact fun h => hz2 (analyticOrderAt_eq_top.mp h).self_of_nhds

private theorem not_pole {lo hi : ℝ} {z : ℂ} (hz : IsZero lo hi z) : z ≠ 1 := by
  rintro rfl
  exact (lt_irrefl 1) (by simpa using hz.2.1)

private noncomputable def order (z : ℂ) : ℕ := analyticOrderNatAt riemannZeta z

private theorem order_cast {lo hi : ℝ} {z : ℂ} (hz : IsZero lo hi z) :
    (order z : ℕ∞) = analyticOrderAt riemannZeta z :=
  Nat.cast_analyticOrderNatAt (order_finite (not_pole hz))

private theorem order_pos {lo hi : ℝ} {z : ℂ} (hz : IsZero lo hi z) : 0 < order z := by
  apply Nat.pos_of_ne_zero
  intro h0
  have h := order_cast hz
  rw [h0, Nat.cast_zero] at h
  exact (analyticOrderAt_ne_zero.mpr
    ⟨analyticOn_riemannZeta z (by simpa using not_pole hz), hz.2.2.2.2⟩) h.symm

/-- A finite population computed from the mathematical zero set. Each zero
    occurs as many times as its analytic order. -/
noncomputable def occurrences (lo hi : ℝ) : List ℂ :=
  (band_finite lo hi).toFinset.toList.flatMap fun z => List.replicate (order z) z

@[simp] theorem mem_occurrences {lo hi : ℝ} {z : ℂ} :
    z ∈ occurrences lo hi ↔ IsZero lo hi z := by
  simp only [occurrences, List.mem_flatMap, Finset.mem_toList, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, List.mem_replicate]
  constructor
  · rintro ⟨w, hw, _, rfl⟩
    exact hw
  · intro hz
    exact ⟨z, hz, Nat.ne_of_gt (order_pos hz), rfl⟩

noncomputable def count (lo hi : ℝ) : ℕ := (occurrences lo hi).length

theorem count_eq_sum (lo hi : ℝ) :
    count lo hi = ∑ z ∈ (band_finite lo hi).toFinset, analyticOrderNatAt riemannZeta z := by
  simp only [count, occurrences, List.length_flatMap, List.length_replicate, Finset.sum_map_toList, order]

/-- Each positive-height zero belongs to exactly one of two adjacent slices. -/
theorem count_append {lo mid hi : ℝ} (hl : lo ≤ mid) (hr : mid ≤ hi) :
    count lo mid + count mid hi = count lo hi := by
  classical
  rw [count_eq_sum, count_eq_sum, count_eq_sum]
  have disjoint : Disjoint (band_finite lo mid).toFinset (band_finite mid hi).toFinset := by
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    have left : IsZero lo mid z := by simpa using h₁
    have right : IsZero mid hi z := by simpa using h₂
    exact (not_lt_of_ge left.2.2.2.1) right.2.2.1
  have union : (band_finite lo mid).toFinset ∪ (band_finite mid hi).toFinset =
      (band_finite lo hi).toFinset := by
    ext z
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact h.mono le_rfl hr
      · exact h.mono hl le_rfl
    · intro h
      rcases le_or_gt z.im mid with hm | hm
      · exact .inl ⟨h.1, h.2.1, h.2.2.1, hm, h.2.2.2.2⟩
      · exact .inr ⟨h.1, h.2.1, hm, h.2.2.2⟩
  rw [← Finset.sum_union disjoint, union]

theorem count_le_of_prefix_bounds {lo hi : ℝ} (hl : 0 ≤ lo) (hr : lo ≤ hi)
    {lower boxes : ℕ} (left : lower ≤ count 0 lo) (right : count 0 hi ≤ lower + boxes) :
    count lo hi ≤ boxes := by
  have joined := count_append hl hr
  omega

private theorem simple_of_nodup {lo hi : ℝ} {z : ℂ} (hz : IsZero lo hi z)
    (h : (occurrences lo hi).Nodup) : analyticOrderAt riemannZeta z = 1 := by
  have him : z ∈ (band_finite lo hi).toFinset.toList := by simpa using hz
  have sub := (List.singleton_sublist.mpr him).flatMap (fun w => List.replicate (order w) w)
  have nodup : (List.replicate (order z) z).Nodup := by
    apply List.Nodup.sublist _ h
    unfold occurrences
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using sub
  have one := Nat.le_antisymm (List.nodup_replicate.mp nodup) (order_pos hz)
  rw [← order_cast hz, one]
  rfl

/-- Disjoint Q80 certificates and an actual upper count exhaust the whole
    complex strip in this window. -/
theorem certify {lo hi : ℝ} {left right : ℕ} {boxes : List Bracket}
    (hl : lo ≤ (q80 left : ℝ)) (hr : (q80 right : ℝ) ≤ hi)
    (geometry : checkBrackets left right boxes = true)
    (zeros : ∀ b ∈ boxes, HasZero b) (upper : count lo hi ≤ boxes.length) :
    Isolated InBracket (fun z => z.re = 1/2) boxes (occurrences lo hi) := by
  apply isolate_checked_brackets geometry _ _ upper
  · intro a b hab z ha hb
    have order : (q80 a.hi : ℝ) < (q80 b.lo : ℝ) := by exact_mod_cast q80_mono hab
    exact (not_lt_of_ge (hb.1.trans ha.2)) order
  · intro b hb
    obtain ⟨z, hz, low, high, hζ⟩ := zeros b hb
    obtain ⟨l, _, _, r⟩ := (checkBrackets_sound geometry).bounds b hb
    have ql : (q80 left : ℝ) < (q80 b.lo : ℝ) := by exact_mod_cast q80_mono l
    have qr : (q80 b.hi : ℝ) < (q80 right : ℝ) := by exact_mod_cast q80_mono r
    have inBand : IsZero lo hi z :=
      ⟨by rw [hz]; norm_num, by rw [hz]; norm_num,
        hl.trans_lt (ql.trans low), high.le.trans (qr.le.trans hr), hζ⟩
    exact ⟨z, mem_occurrences.mpr inBand, ⟨low.le, high.le⟩, hz⟩

/-- Exact endpoints for the third-stage sum, with multiplicity one once
    the window closes via the upper-count theorem. -/
def simpleBox (b : Bracket) : ZeroBox := ⟨q80 b.lo, q80 b.hi, 1⟩

def ValidBox (lo hi : ℝ) (b : ZeroBox) : Prop :=
  b.lower ≤ b.upper ∧ b.upper - b.lower ≤ (1 / 2^64 : ℚ) ∧ 0 < b.multiplicity ∧
    (∃! z : ℂ, IsZero lo hi z ∧ b.contains z) ∧
    (∀ z : ℂ, IsZero lo hi z → b.contains z → analyticOrderAt riemannZeta z = b.multiplicity)

private theorem ValidBox.congr_band {lo hi lo' hi' : ℝ} {b : ZeroBox}
    (valid : ValidBox lo hi b)
    (same : ∀ z, b.contains z → (IsZero lo hi z ↔ IsZero lo' hi' z)) :
    ValidBox lo' hi' b := by
  obtain ⟨ordered, narrow, positive, ⟨z, hz, unique⟩, order⟩ := valid
  refine ⟨ordered, narrow, positive, ⟨z, ⟨(same z hz.2).mp hz.1, hz.2⟩, ?_⟩, ?_⟩
  · exact fun w hw => unique w ⟨(same w hw.2).mpr hw.1, hw.2⟩
  · exact fun w hw inside => order w ((same w inside).mpr hw) inside

/-- A complete list for a half-open height window. The boxes lie inside the
    window, so adjacent windows can be appended at their exact common height. -/
structure Certified (lo hi : ℝ) (boxes : List ZeroBox) : Prop where
  ordered : lo ≤ hi
  fits : ∀ b ∈ boxes, lo < (b.lower : ℝ) ∧ (b.upper : ℝ) ≤ hi
  separated : boxes.Pairwise fun a b => a.upper < b.lower
  onLine : ∀ z, IsZero lo hi z → z.re = 1/2
  validBox : ∀ b ∈ boxes, ValidBox lo hi b
  covers : ∀ z, IsZero lo hi z → ∃ b ∈ boxes, b.contains z

/-- Keep the coordinates used for the witnesses and the count in the result. -/
theorem certified {lo hi : ℝ} {left right : ℕ} {boxes : List Bracket}
    (ordered : lo ≤ hi) (hl : lo ≤ (q80 left : ℝ)) (hr : (q80 right : ℝ) ≤ hi)
    (geometry : checkBrackets left right boxes = true)
    (zeros : ∀ b ∈ boxes, HasZero b) (upper : count lo hi ≤ boxes.length) :
    Certified lo hi (boxes.map simpleBox) := by
  have iso := certify hl hr geometry zeros upper
  have geom := checkBrackets_sound geometry
  refine ⟨ordered, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨bracket, member, rfl⟩ := List.mem_map.mp hb
    obtain ⟨low, _, _, high⟩ := geom.bounds bracket member
    refine ⟨hl.trans_lt ?_, le_trans ?_ hr⟩
    · exact_mod_cast q80_mono low
    · exact_mod_cast (q80_mono high).le
  · exact List.pairwise_map.mpr (geom.apart.imp fun h => q80_mono h)
  · intro z hz
    exact (iso.covers z (mem_occurrences.mpr hz)).1
  · intro box hbox
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbox
    obtain ⟨_, hordered, hwidth, _⟩ := geom.bounds b hb
    have narrow : q80 b.hi - q80 b.lo ≤ (1 / 2^64 : ℚ) := by
      have hw : (b.hi : ℚ) ≤ (b.lo : ℚ) + 2^16 := by exact_mod_cast hwidth
      unfold q80
      rw [← sub_div]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hw])
    obtain ⟨z, hz, hbox, unique⟩ := iso.unique b hb
    refine ⟨(q80_mono hordered).le, narrow, Nat.zero_lt_succ _, ?_, ?_⟩
    · exact ⟨z, ⟨mem_occurrences.mp hz, hbox⟩, fun w hw =>
        unique w (mem_occurrences.mpr hw.1) hw.2⟩
    · intro w hw _
      exact simple_of_nodup hw iso.simple
  · intro z hz
    obtain ⟨b, hb, hbox⟩ := (iso.covers z (mem_occurrences.mpr hz)).2
    exact ⟨simpleBox b, List.mem_map.mpr ⟨b, hb, rfl⟩, hbox⟩

theorem Certified.empty {lo hi : ℝ} (ordered : lo ≤ hi)
    (zeroFree : ∀ z, ¬ IsZero lo hi z) : Certified lo hi [] := by
  refine ⟨ordered, by simp, .nil, ?_, by simp, ?_⟩ <;>
    exact fun z hz => (zeroFree z hz).elim

theorem Certified.append {lo mid hi : ℝ} {as bs : List ZeroBox}
    (left : Certified lo mid as) (right : Certified mid hi bs) :
    Certified lo hi (as ++ bs) := by
  refine ⟨left.ordered.trans right.ordered, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with ha | hb
    · exact ⟨(left.fits b ha).1, (left.fits b ha).2.trans right.ordered⟩
    · exact ⟨left.ordered.trans_lt (right.fits b hb).1, (right.fits b hb).2⟩
  · refine List.pairwise_append.mpr ⟨left.separated, right.separated, ?_⟩
    intro a ha b hb
    exact_mod_cast (left.fits a ha).2.trans_lt (right.fits b hb).1
  · intro z hz
    rcases le_or_gt z.im mid with hm | hm
    · exact left.onLine z ⟨hz.1, hz.2.1, hz.2.2.1, hm, hz.2.2.2.2⟩
    · exact right.onLine z ⟨hz.1, hz.2.1, hm, hz.2.2.2⟩
  · intro b hb
    rcases List.mem_append.mp hb with ha | hb
    · refine (left.validBox b ha).congr_band fun z inside => ⟨?_, ?_⟩
      · exact fun hz => hz.mono le_rfl right.ordered
      · exact fun hz => ⟨hz.1, hz.2.1, hz.2.2.1, inside.2.trans (left.fits b ha).2, hz.2.2.2.2⟩
    · refine (right.validBox b hb).congr_band fun z inside => ⟨?_, ?_⟩
      · exact fun hz => hz.mono left.ordered le_rfl
      · exact fun hz => ⟨hz.1, hz.2.1, (right.fits b hb).1.trans_le inside.1, hz.2.2.2⟩
  · intro z hz
    rcases le_or_gt z.im mid with hm | hm
    · obtain ⟨b, hb, inside⟩ := left.covers z ⟨hz.1, hz.2.1, hz.2.2.1, hm, hz.2.2.2.2⟩
      exact ⟨b, List.mem_append_left _ hb, inside⟩
    · obtain ⟨b, hb, inside⟩ := right.covers z ⟨hz.1, hz.2.1, hm, hz.2.2.2⟩
      exact ⟨b, List.mem_append_right _ hb, inside⟩

/-- The numerical table for a sum with inclusive cutoff `T`. -/
def boxesThrough (T : ℕ) (boxes : List ZeroBox) : List ZeroBox :=
  boxes.filter fun b => decide (b.upper ≤ (T : ℚ))

private theorem mem_boxesThrough {T : ℕ} {boxes : List ZeroBox} {b : ZeroBox} :
    b ∈ boxesThrough T boxes ↔ b ∈ boxes ∧ b.upper ≤ (T : ℚ) := by
  simp [boxesThrough]

/-- Extract a certified prefix at an integer cutoff. The cutoff test
    preserves all boxes whose zeros belong to the prefix. -/
theorem Certified.through {lo hi : ℝ} {boxes : List ZeroBox}
    (valid : Certified lo hi boxes) (T : ℕ) (hl : lo ≤ T) (hr : (T : ℝ) ≤ hi)
    (cut : ∀ b ∈ boxes, b.upper ≤ (T : ℚ) ∨ (T : ℚ) < b.lower) :
    Certified lo T (boxesThrough T boxes) := by
  refine ⟨hl, ?_, valid.separated.filter _, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨member, upper⟩ := mem_boxesThrough.mp hb
    exact ⟨(valid.fits b member).1, by exact_mod_cast upper⟩
  · exact fun z hz => valid.onLine z (hz.mono le_rfl hr)
  · intro b hb
    obtain ⟨member, upper⟩ := mem_boxesThrough.mp hb
    refine (valid.validBox b member).congr_band fun z inside => ⟨?_, ?_⟩
    · exact fun hz => ⟨hz.1, hz.2.1, hz.2.2.1, inside.2.trans (by exact_mod_cast upper), hz.2.2.2.2⟩
    · exact fun hz => hz.mono le_rfl hr
  · intro z hz
    obtain ⟨b, hb, inside⟩ := valid.covers z (hz.mono le_rfl hr)
    refine ⟨b, mem_boxesThrough.mpr ⟨hb, ?_⟩, inside⟩
    rcases cut b hb with le | lt
    · exact le
    · have above : (T : ℝ) < (b.lower : ℝ) := by exact_mod_cast lt
      exact False.elim ((not_lt_of_ge hz.2.2.2.1) (above.trans_le inside.1))

theorem Certified.valid_zero_list {lo hi : ℕ} {boxes : List ZeroBox}
    (valid : Certified (lo : ℝ) (hi : ℝ) boxes) : ValidZeroList lo hi boxes :=
  ⟨valid.onLine, valid.separated, valid.validBox, valid.covers⟩

theorem Certified.critical_line_on {lo hi : ℝ} {boxes : List ZeroBox} {start stop : ℕ}
    (valid : Certified lo hi boxes) (hl : lo ≤ (start : ℝ)) (hr : (stop : ℝ) ≤ hi) :
    CriticalLineOn start stop :=
  fun z hz => valid.onLine z (IsZero.mono hz hl hr)

/-- Keep only the explicit-sum table in the slice input. A separate
    critical-line theorem supplies the rest of the certified height band. -/
def Certified.forSlice {boxes : List ZeroBox} {sumHeight tailHeight : ℕ}
    (sumZeros : Certified 0 (sumHeight : ℝ) boxes)
    (ordered : sumHeight ≤ tailHeight) (tail : CriticalLineOn sumHeight tailHeight) :
    SliceZeroEvidence sumHeight tailHeight where
  boxes := boxes
  valid := sumZeros.valid_zero_list
  orderedHeights := ordered
  tailOnLine := tail

end Buthe.StageTwo.ZetaWindow
