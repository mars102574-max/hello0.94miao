import Buthe.StageTwo.BandPacket

namespace Buthe.StageTwo.SharedBand

open Native Enclosure Complex

/-- One frequency block from the shared band certificate. -/
structure BlockSpec where
  first : Nat
  stop : Nat
  values : List Rect

/-- Every coordinate depends on the same ordered partition and checked coefficients. -/
def BlocksGood (center den W K : Nat) : Nat → Nat → List BlockSpec → Prop
  | first, last, [] => first = last
  | first, last, s :: rest =>
    s.first = first ∧ 0 < first ∧ first ≤ s.stop ∧ 64 * (s.stop - 1 - first) ≤ first ∧
    PacketGood center den W K first first (s.stop - first) s.values ∧
    BlocksGood center den W K s.stop last rest

def headReplay (W K : Nat) (off : Fx) (acc : Rect) : List BlockSpec → Option Rect
  | [] => some acc
  | s :: rest => do
    let r ← replay W s.first s.stop K off s.values
    headReplay W K off (acc.1.add r.1, acc.2.add r.2) rest

/-- The order of the frozen logarithms is bound to the certified frequency partition. -/
def bandAnchors (W : Nat) : List BlockSpec → Option (List Fx)
  | [] => some []
  | s :: rest => do
    let a ← logAnchor W s.first
    return a :: (← bandAnchors W rest)

def headPrepared (W K : Nat) (off : Fx) (weights : List Fx) (acc : Rect) :
    List BlockSpec → List Fx → Option Rect
  | [], [] => some acc
  | s :: rest, a :: anchors => do
    let r ← replayPrepared W s.first s.stop K off a weights s.values
    headPrepared W K off weights (acc.1.add r.1, acc.2.add r.2) rest anchors
  | _, _ => none

/-- Resume the original reduction from a separately checked partial sum. -/
theorem headPrepared_page (W K n : Nat) (off : Fx) (weights : List Fx)
    (acc mid final : Rect) (specs : List BlockSpec) (anchors : List Fx)
    (page : headPrepared W K off weights acc (specs.take n) (anchors.take n) = some mid)
    (rest : headPrepared W K off weights mid (specs.drop n) (anchors.drop n) = some final) :
    headPrepared W K off weights acc specs anchors = some final := by
  induction n generalizing acc specs anchors with
  | zero =>
    have h : acc = mid := Option.some.inj page
    simpa [h] using rest
  | succ n ih =>
    cases specs with
    | nil =>
      cases anchors with
      | nil => exact page.trans (by simpa [headPrepared] using rest)
      | cons => simp [headPrepared] at page
    | cons s ss =>
      cases anchors with
      | nil => simp [headPrepared] at page
      | cons a an =>
        simp only [List.take_succ_cons, headPrepared] at page ⊢
        cases h : replayPrepared W s.first s.stop K off a weights s.values with
        | none => simp [h] at page
        | some r =>
          simp only [h] at page ⊢
          exact ih _ _ _ page rest

theorem headPrepared_project (W : Nat) (result : Option Rect) (v : Rect) (x y : Encl)
    (h : result = some v) (p : project W v = (x, y)) :
    result.map (project W) = some (x, y) := by
  rw [h, Option.map_some, p]

private theorem headPrepared_eq {cn den W K first last : Nat} {specs : List BlockSpec}
    (good : BlocksGood cn den W K first last specs) (off : Fx) (acc : Rect)
    {anchors : List Fx} (logs : bandAnchors W specs = some anchors) :
    headPrepared W K off (sharedWeights (dyadic W) off K) acc specs anchors =
      headReplay W K off acc specs := by
  induction specs generalizing first acc anchors with
  | nil =>
    simp [bandAnchors] at logs
    subst anchors
    rfl
  | cons s rest ih =>
    obtain ⟨_, _, _, _, coeffs, tail⟩ := good
    obtain ⟨a, ha, as, hs, rfl⟩ := by
      simpa only [bandAnchors, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using logs
    simp only [headPrepared, headReplay, replayPrepared_eq ha coeffs.1]
    cases replay W s.first s.stop K off s.values with
    | none => rfl
    | some r => exact ih tail _ hs

private theorem headReplay_sound {point center den W K last : Nat}
    (hd : 0 < den) (hk : 0 < K)
    (width : |sfrac false point den - sfrac false center den| ≤ 64)
    {first : Nat} {acc result : Rect} {specs : List BlockSpec}
    (good : BlocksGood center den W K first last specs)
    (previous : acc.Contains (dyadic W) (BSN.headSumC (1/2+I*(sfrac false point den : ℝ)) first))
    (ok : headReplay W K (offsetAt point center den W) acc specs = some result) :
    result.Contains (dyadic W) (BSN.headSumC (1/2+I*(sfrac false point den : ℝ)) last) := by
  induction specs generalizing first acc with
  | nil =>
    change first = last at good
    change some acc = some result at ok
    cases good
    cases ok
    exact previous
  | cons s xs ih =>
    obtain ⟨seam, pos, hle, size, coeffs, tail⟩ := good
    obtain ⟨r, hr, next⟩ := (Option.bind_eq_some_iff.mp ok)
    have block := atPoint hd pos hk hle size width coeffs (seam ▸ hr)
    apply ih tail _ next
    rw [BSN.head_add_block _ first (s.stop-first) s.stop (Nat.ble_eq.mpr pos)
      (Nat.beq_eq.mpr (Nat.add_sub_of_le hle))]
    exact ⟨Fx.add_encloses previous.1 block.1, Fx.add_encloses previous.2 block.2⟩

/-- Project the whole head sum once. No per-frequency proof terms are needed at an endpoint. -/
theorem head_checked (point center den W K last : Nat) (specs : List BlockSpec) (x y : Encl)
    (good : BlocksGood center den W K 1 last specs)
    (hd : 0 < den) (hk : 0 < K)
    (width : point ≤ center + 64*den ∧ center ≤ point + 64*den)
    (ok : (headReplay W K (offsetAt point center den W) (Fx.zero,Fx.zero) specs).map (project W) =
      some (x, y)) :
    Enclosure.Complex.IsNear (BSN.headSumC (1/2+I*(sfrac false point den : ℝ)) last)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  have d : (0:ℝ) < den := by exact_mod_cast hd
  have w : |sfrac false point den - sfrac false center den| ≤ 64 := by
    simp only [sfrac_false_div, ← sub_div, abs_div, abs_of_pos d, div_le_iff₀ d, abs_le]
    obtain ⟨hl,hr⟩ := width
    have a : (point:ℝ) ≤ center+64*den := by exact_mod_cast hl
    have b : (center:ℝ) ≤ point+64*den := by exact_mod_cast hr
    constructor <;> linarith
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  subst x
  subst y
  have zero : Rect.Contains (dyadic W) (Fx.zero, Fx.zero)
      (BSN.headSumC (1/2+I*(sfrac false point den : ℝ)) 1) := by
    simp only [BSN.headSumC, Finset.Ico_self, Finset.sum_empty, Rect.Contains,
      Complex.zero_re, Complex.zero_im]
    exact ⟨Fx.zero_encloses, Fx.zero_encloses⟩
  have h := headReplay_sound hd hk w good zero hv
  exact ⟨Fx.toEncl_encloses h.1, Fx.toEncl_encloses h.2⟩

/-- Check the literal logarithm vector once per band and the weights once per endpoint. -/
theorem head_prepared_checked (point center den W K last : Nat) (specs : List BlockSpec)
    (anchors weights : List Fx) (x y : Encl) (good : BlocksGood center den W K 1 last specs)
    (logs : bandAnchors W specs = some anchors)
    (hw : sharedWeights (dyadic W) (offsetAt point center den W) K = weights)
    (hd : 0 < den) (hk : 0 < K)
    (width : point ≤ center + 64*den ∧ center ≤ point + 64*den)
    (ok : (headPrepared W K (offsetAt point center den W) weights (Fx.zero,Fx.zero)
      specs anchors).map (project W) = some (x,y)) :
    Enclosure.Complex.IsNear (BSN.headSumC (1/2+I*(sfrac false point den : ℝ)) last)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  subst weights
  rw [headPrepared_eq good _ _ logs] at ok
  exact head_checked point center den W K last specs x y good hd hk width ok

end Buthe.StageTwo.SharedBand

