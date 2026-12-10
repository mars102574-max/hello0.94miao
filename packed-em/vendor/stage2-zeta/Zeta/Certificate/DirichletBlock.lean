module

public import Zeta.Certificate.DirichletHead

@[expose] public section

namespace BSN

open Complex Enclosure Native

/-- A block starts at an actual integer index, independently of all earlier phases. -/
noncomputable def dirichletBlockValue (s : ℂ) (start length : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico start (start + length), (n : ℂ) ^ (-s)

def blockTerms (tn td W start : ℕ) (H : Fx) : ℕ → Option (Fx × Fx)
  | 0 => some (Fx.zero, Fx.zero)
  | k + 1 => do
    let previous ← blockTerms tn td W start H k
    let Q := dyadic W
    let n := start + k
    let logN ← (logNat n W).bind (Fx.ofEncl Q)
    let invRoot ← (invSqrtNat n Q).bind (Fx.ofEncl Q)
    let (c, s) ← Fx.cosSin Q H (Fx.mul Q (Fx.ofRat false tn td Q) logN)
    return (Fx.add previous.1 (Fx.mul Q c invRoot), Fx.sub previous.2 (Fx.mul Q s invRoot))

def dirichletBlock (tn td W start length : ℕ) : Option (Encl × Encl) := do
  let Q := dyadic W
  let H ← (Fx.ofEncl Q piEncl).map (Fx.divNat 2)
  let (x, y) ← blockTerms tn td W start H length
  return (Fx.toEncl Q x, Fx.toEncl Q y)

private theorem blockTerms_sound {tn td W start : ℕ} (hs : 0 < start) (hd : 0 < td)
    {H : Fx} (hH : H.Encloses (dyadic W) (Real.pi / 2)) :
    ∀ k S, blockTerms tn td W start H k = some S →
      S.1.Encloses (dyadic W) (dirichletBlockValue (1/2 + I * (sfrac false tn td : ℝ)) start k).re ∧
      S.2.Encloses (dyadic W) (dirichletBlockValue (1/2 + I * (sfrac false tn td : ℝ)) start k).im
  | 0, _, h => by
    cases h
    simp [dirichletBlockValue, Fx.zero_encloses]
  | k+1, _, h => by
    simp only [blockTerms, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨S, hS, L, ⟨l, hl, hL⟩, V, ⟨v, hv, hV⟩, cs, hcs, rfl⟩ := h
    have hQ := dyadic_pos W
    obtain ⟨hc, hsin⟩ := Fx.cosSin_encloses hQ hH
      (Fx.mul_encloses hQ (Fx.ofRat_encloses hQ hd false)
        (Fx.ofEncl_encloses hQ (logNat_encloses hl) hL)) hcs
    have hi := Fx.ofEncl_encloses hQ (invSqrtNat_encloses hv) hV
    obtain ⟨pr, pi⟩ := blockTerms_sound hs hd hH k S hS
    have next (s : ℂ) : dirichletBlockValue s start (k + 1) =
        dirichletBlockValue s start k + ((start + k : ℕ) : ℂ) ^ (-s) := by
      simp only [dirichletBlockValue, ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right start k)]
    rw [next, cpow_neg_s_mk (sfrac false tn td) tn td (start+k) rfl
      (Nat.ble_eq.mpr (by omega))]
    constructor
    · simpa [sfrac_false_div, mul_comm, -Nat.cast_add] using Fx.add_encloses pr (Fx.mul_encloses hQ hc hi)
    · simpa [sfrac_false_div, mul_comm, sub_eq_add_neg, -Nat.cast_add] using Fx.sub_encloses pi (Fx.mul_encloses hQ hsin hi)

theorem dirichletBlock_checked (t : ℝ) (tn td W start length : ℕ)
    (ht : t = sfrac false tn td) (hd : Nat.ble 1 td = true) (hs : Nat.ble 1 start = true)
    (x y : Encl) (checked : decide (dirichletBlock tn td W start length = some (x, y)) = true) :
    Enclosure.Complex.IsNear (dirichletBlockValue (1/2 + I * (t : ℂ)) start length)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  subst t
  have h := of_decide_eq_true checked
  simp only [dirichletBlock, bind, pure, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨H, hH, S, hS, rfl, rfl⟩ := h
  obtain ⟨hx, hy⟩ := blockTerms_sound (Nat.le_of_ble_eq_true hs) (Nat.le_of_ble_eq_true hd)
    (halfPi_encloses hH) length S hS
  exact ⟨Fx.toEncl_encloses hx, Fx.toEncl_encloses hy⟩

theorem head_add_block (s : ℂ) (start length stop : ℕ) (hs : Nat.ble 1 start = true)
    (he : Nat.beq (start + length) stop = true) :
    headSumC s stop = headSumC s start + dirichletBlockValue s start length := by
  rw [← Nat.eq_of_beq_eq_true he]
  exact (Finset.sum_Ico_consecutive _ (Nat.le_of_ble_eq_true hs) (Nat.le_add_right start length)).symm

end BSN
