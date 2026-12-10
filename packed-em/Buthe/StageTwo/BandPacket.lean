import Buthe.StageTwo.BandReplay

namespace Buthe.StageTwo.SharedBand

open Finset Native Enclosure

private def mergeCoefficients (left right : List Rect) : List Rect :=
  List.zipWith (fun (a b : Rect) => (a.1.add b.1, a.2.add b.2)) left right

def PacketGood (cn cd W K anchor start len : ℕ) (cs : List Rect) : Prop :=
  cs.length = K ∧ ∀ k < K, cs[k]!.Contains (dyadic W)
    (partialCoefficient (sfrac false cn cd) anchor start len k)

theorem merge_good {cn cd W K anchor start len more : ℕ} {a b : List Rect}
    (ha : PacketGood cn cd W K anchor start len a)
    (hb : PacketGood cn cd W K anchor (start+len) more b) :
    PacketGood cn cd W K anchor start (len+more) (mergeCoefficients a b) := by
  have size : (mergeCoefficients a b).length = K := by simp [mergeCoefficients, ha.1, hb.1]
  refine ⟨size, ?_⟩
  intro k hk
  have la : k < a.length := ha.1.symm ▸ hk
  have lb : k < b.length := hb.1.symm ▸ hk
  have lm : k < (mergeCoefficients a b).length := size.symm ▸ hk
  obtain ⟨ar,ai⟩ := ha.2 k hk
  obtain ⟨br,bi⟩ := hb.2 k hk
  rw [getElem!_pos (mergeCoefficients a b) k lm]
  simp only [mergeCoefficients, List.getElem_zipWith]
  simp only [getElem!_pos a k la, getElem!_pos b k lb] at ar ai br bi
  have add : partialCoefficient (sfrac false cn cd) anchor start (len+more) k =
      partialCoefficient (sfrac false cn cd) anchor start len k +
      partialCoefficient (sfrac false cn cd) anchor (start+len) more k := by
    unfold partialCoefficient
    rw [← Nat.add_assoc]
    exact (sum_Ico_consecutive _ (Nat.le_add_right start len) (Nat.le_add_right (start+len) more)).symm
  rw [add]
  exact ⟨Fx.add_encloses ar br, Fx.add_encloses ai bi⟩

/-- The page tree bounds kernel recursion depth. Each page keeps the same
    centre, grid and logarithmic anchor even when the last page is shorter. -/
def packet (cn cd W K anchor start : ℕ) (len : ℕ) : Option (List Rect) :=
  if _h : len ≤ 32 then coefficientPage cn cd W K anchor start len else do
    let mid := len / 2
    let a ← packet cn cd W K anchor start mid
    let b ← packet cn cd W K anchor (start+mid) (len-mid)
    return mergeCoefficients a b
termination_by len
decreasing_by all_goals omega

theorem packet_sound {cn cd W K first start len : ℕ} {cs : List Rect}
    (hd : 0 < cd) (hs : 0 < start) (ok : packet cn cd W K first start len = some cs) :
    PacketGood cn cd W K first start len cs := by
  rw [packet] at ok
  split at ok
  · exact coefficientPage_sound hd hs ok
  · obtain ⟨a,ha,b,hb,rfl⟩ := by
      simpa only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using ok
    have left := packet_sound hd hs ha
    have right := packet_sound hd (show 0 < start+len/2 by omega) hb
    simpa only [Nat.add_sub_of_le (Nat.div_le_self len 2)] using merge_good left right
termination_by len
decreasing_by all_goals omega

def offsetAt (point center denominator W : ℕ) : Fx :=
  (Fx.ofRat false point denominator (dyadic W)).sub (Fx.ofRat false center denominator (dyadic W))

private theorem offset_sound (p c d W : ℕ) (hd : 0 < d) :
    (offsetAt p c d W).Encloses (dyadic W) (sfrac false p d - sfrac false c d) :=
  Fx.sub_encloses (Fx.ofRat_encloses (dyadic_pos W) hd false)
    (Fx.ofRat_encloses (dyadic_pos W) hd false)

/-- The same certified packet can be applied to as many rational heights as
    occur in its band. Only these endpoint-specific results vary. -/
theorem atPoint {point center denominator W first stop K : ℕ} {cs : List Rect} {r : Rect}
    (hd : 0 < denominator) (hf : 0 < first) (hk : 0 < K) (hfs : first ≤ stop)
    (size : 64*(stop-1-first) ≤ first)
    (width : |sfrac false point denominator - sfrac false center denominator| ≤ 64)
    (good : PacketGood center denominator W K first first (stop-first) cs)
    (ok : replay W first stop K (offsetAt point center denominator W) cs = some r) :
    r.Contains (dyadic W) (BSN.dirichletBlockValue
      (1/2+Complex.I*(sfrac false point denominator : ℝ)) first (stop-first)) := by
  have last : first+(stop-first) = stop := Nat.add_sub_of_le hfs
  have coeff (k : ℕ) (h : k < K) : (cs[k]!).Contains (dyadic W)
      (coefficient (sfrac false center denominator) first stop k) := by
    simpa only [partialCoefficient, coefficient, last] using good.2 k h
  have value := @replay_sound W first stop K (sfrac false center denominator)
    (sfrac false point denominator - sfrac false center denominator)
    cs (offsetAt point center denominator W) r hf hk size width
    (offset_sound point center denominator W hd) good.1 coeff ok
  simp only [Complex.ofReal_sub, add_sub_cancel] at value
  simpa only [BSN.dirichletBlockValue, last] using value

def project (W : ℕ) (r : Rect) : Encl × Encl :=
  (Fx.toEncl (dyadic W) r.1, Fx.toEncl (dyadic W) r.2)

/-- Literal rectangles at each endpoint can be consumed by the ordinary
    complex arithmetic layer without recomputing the shared packet. -/
theorem checked (point center denominator W first stop K : ℕ) (cs : List Rect)
    (x y : Encl) (good : PacketGood center denominator W K first first (stop-first) cs)
    (hd : 0 < denominator) (hf : 0 < first) (hk : 0 < K) (hfs : first ≤ stop)
    (size : 64*(stop-1-first) ≤ first)
    (width : point ≤ center+64*denominator ∧ center ≤ point+64*denominator)
    (ok : (replay W first stop K (offsetAt point center denominator W) cs).map (project W)
      = some (x,y)) :
    Enclosure.Complex.IsNear (BSN.dirichletBlockValue
      (1/2+Complex.I*(sfrac false point denominator : ℝ)) first (stop-first))
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  have d : (0:ℝ) < denominator := by exact_mod_cast hd
  have w : |sfrac false point denominator - sfrac false center denominator| ≤ 64 := by
    simp only [sfrac_false_div, ← sub_div, abs_div, abs_of_pos d, div_le_iff₀ d, abs_le]
    obtain ⟨hl,hr⟩ := width
    have a : (point:ℝ) ≤ center+64*denominator := by exact_mod_cast hl
    have b : (center:ℝ) ≤ point+64*denominator := by exact_mod_cast hr
    constructor <;> linarith
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  subst x; subst y
  have h := atPoint hd hf hk hfs size w good hv
  exact ⟨Fx.toEncl_encloses h.1, Fx.toEncl_encloses h.2⟩

end Buthe.StageTwo.SharedBand
