import Buthe.StageTwo.BandCoefficients
import Buthe.StageTwo.BandTrig

namespace Buthe.StageTwo.SharedBand

open Complex Finset Native Enclosure DirichletInterpolation

private def plus (a b : Rect) : Rect := (a.1.add b.1, a.2.add b.2)
private def timesReal (Q : ℕ) (a : Rect) (x : Fx) : Rect :=
  (Fx.mulExact Q a.1 x, Fx.mulExact Q a.2 x)
private def times (Q : ℕ) (a b : Rect) : Rect :=
  ((Fx.mulExact Q a.1 b.1).sub (Fx.mulExact Q a.2 b.2),
   (Fx.mulExact Q a.1 b.2).add (Fx.mulExact Q a.2 b.1))

private theorem plus_sound {Q : ℕ} {a b : Rect} {z w : ℂ}
    (ha : a.Contains Q z) (hb : b.Contains Q w) : (plus a b).Contains Q (z+w) :=
  ⟨Fx.add_encloses ha.1 hb.1, Fx.add_encloses ha.2 hb.2⟩

private theorem timesReal_sound {Q : ℕ} (q : 0 < Q) {a : Rect} {z : ℂ} {b : Fx} {x : ℝ}
    (ha : a.Contains Q z) (hb : b.Encloses Q x) : (timesReal Q a b).Contains Q (z*x) := by
  constructor
  · simpa [timesReal, Complex.mul_re] using Fx.mulExact_encloses q ha.1 hb
  · simpa [timesReal, Complex.mul_im] using Fx.mulExact_encloses q ha.2 hb

private theorem times_sound {Q : ℕ} (q : 0 < Q) {a b : Rect} {z w : ℂ}
    (ha : a.Contains Q z) (hb : b.Contains Q w) : (times Q a b).Contains Q (z*w) := by
  exact ⟨Fx.sub_encloses (Fx.mulExact_encloses q ha.1 hb.1) (Fx.mulExact_encloses q ha.2 hb.2),
    Fx.add_encloses (Fx.mulExact_encloses q ha.1 hb.2) (Fx.mulExact_encloses q ha.2 hb.1)⟩

/-- Evaluate the Taylor coefficients with a recurrent scalar weight x^k/k!. -/
def evaluate (Q : ℕ) (offset : Fx) (k : ℕ) (weight : Fx) : List Rect → Rect
  | [] => (Fx.zero, Fx.zero)
  | c :: cs => plus (timesReal Q c weight)
      (evaluate Q offset (k+1) (Fx.divNat (k+1) (Fx.mulExact Q weight offset)) cs)

private def weightList (Q : ℕ) (offset : Fx) : ℕ → ℕ → Fx → List Fx
  | 0, _, _ => []
  | n+1, k, weight =>
      weight :: weightList Q offset n (k+1)
        (Fx.divNat (k+1) (Fx.mulExact Q weight offset))

/-- Taylor weights depend on an endpoint and its band centre, not on the
    frequency block. Compute them once and reuse them for every block. -/
def sharedWeights (Q : ℕ) (offset : Fx) (K : ℕ) : List Fx :=
  weightList Q offset K 0 (Fx.ofInt Q 1)

private def evaluateWithWeights (Q : ℕ) : List Fx → List Rect → Rect
  | [], _ => (Fx.zero, Fx.zero)
  | _, [] => (Fx.zero, Fx.zero)
  | weight :: weights, coeff :: coeffs =>
      plus (timesReal Q coeff weight) (evaluateWithWeights Q weights coeffs)

private theorem evaluateWithWeights_eq (Q : ℕ) (off : Fx) (k : ℕ) (weight : Fx)
    (cs : List Rect) :
    evaluateWithWeights Q (weightList Q off cs.length k weight) cs =
      evaluate Q off k weight cs := by
  induction cs generalizing k weight with
  | nil => rfl
  | cons c cs ih =>
    simpa [evaluateWithWeights, weightList, evaluate] using
      congrArg (plus (timesReal Q c weight))
        (ih (k+1) (Fx.divNat (k+1) (Fx.mulExact Q weight off)))

theorem evaluate_sound {Q : ℕ} (q : 0 < Q) {off : Fx} {x : ℝ} (hx : off.Encloses Q x)
    (cs : List Rect) (k : ℕ) (weight : Fx) (hw : weight.Encloses Q (x^k/k.factorial))
    (f : ℕ → ℂ) (hc : ∀ j < cs.length, cs[j]!.Contains Q (f (k+j))) :
    (evaluate Q off k weight cs).Contains Q
      (∑ j ∈ range cs.length, f (k+j) * (x : ℂ)^(k+j) / (k+j).factorial) := by
  induction cs generalizing k weight with
  | nil => simp [evaluate, Rect.Contains, Fx.zero_encloses]
  | cons c cs ih =>
    have hnext : (Fx.divNat (k+1) (Fx.mulExact Q weight off)).Encloses Q
        (x^(k+1)/(k+1).factorial) := by
      convert Fx.divNat_encloses q (Nat.succ_pos k) (Fx.mulExact_encloses q hw hx) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    have hc0 := hc 0 (by simp)
    simp only [Nat.add_zero, List.getElem!_cons_zero] at hc0
    have hs := ih (k+1) _ hnext (fun j hj => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem!_cons_succ] using hc (j+1) (by simpa using hj))
    have hsum := plus_sound (timesReal_sound q hc0 hw) hs
    rw [List.length_cons, sum_range_succ']
    have index (j : ℕ) : k+1+j = k+(j+1) := by omega
    simpa only [evaluate, Nat.add_zero, index, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_div_assoc, add_comm (∑ _j ∈ _, _)] using hsum

def rotation (W first : ℕ) (offset : Fx) : Option Rect := do
  let Q := dyadic W
  let H ← (Fx.ofEncl Q piEncl).map (Fx.divNat 2)
  let L ← (logNat first W).bind (Fx.ofEncl Q)
  let (C,S) ← batchCosSin W H (Fx.mulExact Q L offset)
  return (C,S.neg)

private theorem rotation_sound {W first : ℕ} {x : ℝ} {off : Fx} {a : Rect}
    (hx : off.Encloses (dyadic W) x) (ok : rotation W first off = some a) :
    a.Contains (dyadic W) (phase first x) := by
  obtain ⟨H,hH,L,⟨l,hl,hL⟩,cs,hcs,rfl⟩ := by
    simpa only [rotation, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using ok
  have lg := Fx.ofEncl_encloses (dyadic_pos W) (logNat_encloses hl) hL
  have ⟨c,s⟩ := batchCosSin_sound (halfPi_encloses hH)
    (Fx.mulExact_encloses (dyadic_pos W) lg hx) hcs
  have arg : -I * (Real.log first : ℂ) * x =
      ((-(Real.log first * x) : ℝ) : ℂ) * I := by push_cast; ring
  rw [phase, arg, Complex.exp_mul_I]
  constructor
  · simpa only [Complex.cos_ofReal_re, Complex.add_re, Complex.mul_I_re, Complex.sin_ofReal_im,
      neg_zero, add_zero, Real.cos_neg] using c
  · simpa only [Complex.cos_ofReal_im, Complex.add_im, Complex.mul_I_im, Complex.sin_ofReal_re,
      zero_add, Real.sin_neg] using Fx.neg_encloses s

def replay (W first stop K : ℕ) (off : Fx) (cs : List Rect) : Option Rect := do
  let Q := dyadic W
  let rot ← rotation W first off
  let val := times Q rot (evaluate Q off 0 (Fx.ofInt Q 1) cs)
  -- radius 1 K ≤ 2/K! for K ≥ 1 and |offset|·log(stop/first) ≤ 1.
  let R := (2 * (stop-first) * Q + K.factorial - 1) / K.factorial
  return (val.1.addRad R, val.2.addRad R)

theorem replay_sound {W first stop K : ℕ} {center delta : ℝ} {cs : List Rect} {off : Fx}
    {result : Rect} (hf : 0 < first) (hk : 0 < K) (size : 64*(stop-1-first) ≤ first)
    (width : |delta| ≤ 64) (hx : off.Encloses (dyadic W) delta) (length : cs.length = K)
    (hc : ∀ k < K, cs[k]!.Contains (dyadic W) (coefficient center first stop k))
    (ok : replay W first stop K off cs = some result) :
    result.Contains (dyadic W) (∑ n ∈ Ico first stop, (n:ℂ)^(-(1/2+I*(center+delta)))) := by
  obtain ⟨rot,hr,rfl⟩ := by
    simpa only [replay, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using ok
  have q := dyadic_pos W
  have hp := evaluate_sound q hx cs 0 (Fx.ofInt (dyadic W) 1) (by simpa using Fx.ofInt_encloses q (1:ℤ))
    (coefficient center first stop) (fun j hj => by simpa using hc j (length ▸ hj))
  simp only [length, Nat.zero_add] at hp
  have val := times_sound q (rotation_sound hx hr) hp
  have err := error center delta 1 first stop K hf
    (fun n hn => unit_spread first stop n delta hf hn size width) (by exact_mod_cast Nat.lt_succ_of_le hk)
  have fac : (0:ℝ) < K.factorial := by positivity
  have kr : (1:ℝ) ≤ K := by exact_mod_cast hk
  have factor : ((K:ℝ)+1) / (K+1-1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have er : (stop-first:ℕ) * radius 1 K ≤ (2*((stop-first:ℕ):ℝ))/K.factorial := by
    unfold radius
    rw [one_pow]
    calc
      _ ≤ ((stop-first:ℕ):ℝ) * (1/K.factorial * 2) := by gcongr
      _ = _ := by ring
  have rounded := Fx.le_ceilDiv_mul (2*(stop-first)*dyadic W) (Nat.factorial_pos K)
  have budget : (stop-first:ℕ) * radius 1 K ≤
      (((2*(stop-first)*dyadic W+K.factorial-1)/K.factorial : ℕ) : ℝ) / dyadic W := by
    apply er.trans
    rw [div_le_div_iff₀ fac (by exact_mod_cast q)]
    exact_mod_cast rounded
  constructor
  · apply Fx.encloses_of_poly val.1 _ budget
    exact (Complex.abs_re_le_norm _).trans err
  · apply Fx.encloses_of_poly val.2 _ budget
    exact (Complex.abs_im_le_norm _).trans err

/-- An anchor depends only on the frequency and working precision. -/
def logAnchor (W first : ℕ) : Option Fx := (logNat first W).bind (Fx.ofEncl (dyadic W))

/-- Replay one block using the band's checked logarithm and this endpoint's weights. -/
def replayPrepared (W first stop K : ℕ) (off anchor : Fx) (weights : List Fx)
    (cs : List Rect) : Option Rect := do
  let Q := dyadic W
  let H ← (Fx.ofEncl Q piEncl).map (Fx.divNat 2)
  let (c,s) ← batchCosSin W H (Fx.mulExact Q anchor off)
  let val := times Q (c,s.neg) (evaluateWithWeights Q weights cs)
  let R := (2 * (stop-first) * Q + K.factorial - 1) / K.factorial
  return (val.1.addRad R, val.2.addRad R)

theorem replayPrepared_eq {W first stop K : ℕ} {off anchor : Fx} {cs : List Rect}
    (ha : logAnchor W first = some anchor) (len : cs.length = K) :
    replayPrepared W first stop K off anchor (sharedWeights (dyadic W) off K) cs =
      replay W first stop K off cs := by
  have he := evaluateWithWeights_eq (dyadic W) off 0 (Fx.ofInt (dyadic W) 1) cs
  rw [len] at he
  change evaluateWithWeights (dyadic W) (sharedWeights (dyadic W) off K) cs = _ at he
  unfold logAnchor at ha
  simp [replayPrepared, replay, rotation, he, ha]
  simp [Option.bind_assoc]

end Buthe.StageTwo.SharedBand
