import PackedDot
import Buthe.StageTwo.BandHead

namespace Buthe.StageTwo.PackedBand
open Complex Finset Native Enclosure DirichletInterpolation SharedBand FastStage2

set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

abbrev workScale : Nat := 1024 * 10^70
abbrev bits : Nat := 244
abbrev Q : Nat := 2^bits
abbrev degree : Nat := 48
abbrev bound : Nat := 2^(bits+100)
abbrev stride : Nat := 2*(bits+101)+6
abbrev den : Nat := 2^80

private theorem q_eq : dyadic workScale = Q := by decide
private theorem q_pos : 0 < Q := by decide
private theorem room : degree * ((2*bound)*(2*bound)) ≤ 2^stride := by decide

structure Block where
  first : Nat
  stop : Nat
  anchor : Fx
  re : CoeffVector
  im : CoeffVector
  deriving Repr

def pack (s : BlockSpec) (a : Fx) : Option Block := do
  let xs := s.values.map Prod.fst
  let ys := s.values.map Prod.snd
  if fits bound xs && fits bound ys then
    some ⟨s.first,s.stop,a,packCoeff stride bound xs,packCoeff stride bound ys⟩
  else none

def prepare : List BlockSpec → List Fx → Option (List Block)
  | [], [] => some []
  | s::ss, a::as => do return (← pack s a) :: (← prepare ss as)
  | _, _ => none

def weightsAux (off : Fx) : Nat → Nat → Fx → List Fx
  | 0, _, _ => []
  | n+1, k, a => a :: weightsAux off n (k+1) (Fx.divNat (k+1) (Fx.mulExact Q a off))

private theorem weights_spec {off : Fx} {x : ℝ} (hx : off.Encloses Q x)
    (n k : Nat) (a : Fx) (ha : a.Encloses Q (x^k/k.factorial)) :
    (weightsAux off n k a).length = n ∧ ∀ i < n,
      ((weightsAux off n k a).getD i Fx.zero).Encloses Q (x^(k+i)/(k+i).factorial) := by
  induction n generalizing k a with
  | zero => simp [weightsAux]
  | succ n ih =>
    have hnext : (Fx.divNat (k+1) (Fx.mulExact Q a off)).Encloses Q
        (x^(k+1)/(k+1).factorial) := by
      convert Fx.divNat_encloses q_pos (Nat.succ_pos k) (Fx.mulExact_encloses q_pos ha hx) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    obtain ⟨len, hv⟩ := ih _ _ hnext
    refine ⟨by simp [weightsAux,len], ?_⟩
    intro i hi
    cases i with
    | zero => simpa [weightsAux] using ha
    | succ i => simpa [weightsAux,Nat.add_right_comm,Nat.add_assoc] using hv i (by omega)

def weightVector (off : Fx) : Option WeightVector := do
  let ws := weightsAux off degree 0 (Fx.ofInt Q 1)
  if fits bound ws then some (packWeight stride bound ws) else none

private theorem component {cs : List Rect} {vals : Nat → ℂ} {x : ℝ} {off : Fx}
    (hx : off.Encloses Q x) (hc : cs.length = degree)
    (pick : Rect → Fx) (part : ℂ → ℝ)
    (hs : ∀ k < degree, (pick cs[k]!).Encloses Q (part (vals k)))
    (hf : fits bound (cs.map pick) = true)
    {pw : WeightVector} (hpw : weightVector off = some pw) :
    (packedDot bits stride degree bound (packCoeff stride bound (cs.map pick)) pw).Encloses Q
      (∑ i ∈ range degree, part (vals i) * (x^i / i.factorial)) := by
  let ws := weightsAux off degree 0 (Fx.ofInt Q 1)
  obtain ⟨wl, wx⟩ := weights_spec hx degree 0 (Fx.ofInt Q 1)
    (by simpa using (Fx.ofInt_encloses q_pos (1:ℤ)))
  change (if fits bound ws then some (packWeight stride bound ws) else none) = some pw at hpw
  have wf : fits bound ws = true := by split at hpw <;> simp_all
  have eq : packWeight stride bound ws = pw := by simpa only [wf, ite_true, Option.some.injEq] using hpw
  rw [← eq]
  apply packedDot_sound (by decide) (by simpa using hc) wl room hf wf
  · intro i hi
    have h : i < cs.length := hc ▸ hi
    rw [List.getD_eq_getElem _ _ (by simpa using h : i < (cs.map pick).length), List.getElem_map]
    simpa only [getElem!_pos cs i h] using hs i hi
  · intro i hi
    simpa [ws] using wx i hi

def polynomial (b : Block) (w : WeightVector) : Rect :=
  (packedDot bits stride degree bound b.re w, packedDot bits stride degree bound b.im w)

private theorem poly_ok {s : BlockSpec} {anchor off : Fx} {wp : WeightVector}
    {b : Block} {center x : ℝ}
    (hp : pack s anchor = some b) (hw : weightVector off = some wp) (hx : off.Encloses Q x)
    (hl : s.values.length = degree) (hc : ∀ k < degree,
      s.values[k]!.Contains Q (coefficient center s.first s.stop k)) :
    (polynomial b wp).Contains Q (∑ k ∈ range degree,
      coefficient center s.first s.stop k * (x:ℂ)^k/k.factorial) := by
  by_cases h : fits bound (s.values.map Prod.fst) && fits bound (s.values.map Prod.snd)
  · have eq := hp
    simp [pack,h] at eq
    subst b
    have ⟨hr,hi⟩ : fits bound (s.values.map Prod.fst) = true ∧ fits bound (s.values.map Prod.snd) = true := by simpa only [Bool.and_eq_true] using h
    constructor
    · simpa [polynomial,Complex.re_sum,← Complex.ofReal_pow,← Complex.ofReal_natCast,
        Complex.div_ofReal_re,Complex.mul_re,mul_div_assoc] using
        component hx hl Prod.fst Complex.re (fun k hk => (hc k hk).1) hr hw
    · simpa [polynomial,Complex.im_sum,← Complex.ofReal_pow,← Complex.ofReal_natCast,
        Complex.div_ofReal_im,Complex.mul_im,mul_div_assoc] using
        component hx hl Prod.snd Complex.im (fun k hk => (hc k hk).2) hi hw
  · simp [pack,h] at hp


noncomputable abbrev ht (p : Nat) : ℝ := sfrac false p den

def offset (p c : Nat) : Fx := offsetAt p c den workScale

private theorem offset_ok (p c : Nat) : (offset p c).Encloses Q (ht p - ht c) :=
  Fx.sub_encloses (Fx.ofRat_encloses q_pos (by decide : 0 < den) false)
    (Fx.ofRat_encloses q_pos (by decide : 0 < den) false)

def product (a b : Rect) : Rect :=
  ((Fx.mulExact Q a.1 b.1).sub (Fx.mulExact Q a.2 b.2),
   (Fx.mulExact Q a.1 b.2).add (Fx.mulExact Q a.2 b.1))

private theorem product_ok {a b : Rect} {z w : ℂ} (ha : a.Contains Q z) (hb : b.Contains Q w) :
    (product a b).Contains Q (z*w) :=
  ⟨Fx.sub_encloses (Fx.mulExact_encloses q_pos ha.1 hb.1) (Fx.mulExact_encloses q_pos ha.2 hb.2),
   Fx.add_encloses (Fx.mulExact_encloses q_pos ha.1 hb.2) (Fx.mulExact_encloses q_pos ha.2 hb.1)⟩

def finishBlock (b : Block) (rot : Rect) (w : WeightVector) : Rect :=
  let r := product (rot.1,rot.2.neg) (polynomial b w)
  let e := (2*(b.stop-b.first)*Q + degree.factorial - 1)/degree.factorial
  (r.1.addRad e,r.2.addRad e)

private theorem phase_ok {n : Nat} {x : ℝ} {cs : Rect}
    (hc : cs.1.Encloses Q (Real.cos (Real.log n*x)))
    (hs : cs.2.Encloses Q (Real.sin (Real.log n*x))) :
    Rect.Contains Q (cs.1,cs.2.neg) (phase n x) := by
  have arg : -I * (Real.log n : ℂ) * x = ((-(Real.log n*x) : ℝ) : ℂ)*I := by push_cast; ring
  rw [phase,arg,Complex.exp_mul_I]
  constructor
  · simpa only [Complex.cos_ofReal_re, Complex.add_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero, Real.cos_neg] using hc
  · simpa only [Complex.cos_ofReal_im, Complex.add_im, Complex.mul_I_im, Complex.sin_ofReal_re, zero_add, Real.sin_neg] using Fx.neg_encloses hs

private theorem finish_ok {cn p : Nat} {s : BlockSpec} {a off : Fx} {b : Block}
    {pw : WeightVector} {rot : Rect} (hp : pack s a = some b) (hw : weightVector off = some pw)
    (hx : off.Encloses Q (ht p - ht cn))
    (good : PacketGood cn den workScale degree s.first s.first (s.stop-s.first) s.values)
    (hf : 0 < s.first) (hs : s.first ≤ s.stop)
    (size : 64*(s.stop-1-s.first) ≤ s.first) (width : |ht p - ht cn| ≤ 64)
    (hc : rot.1.Encloses Q (Real.cos (Real.log s.first * (ht p - ht cn))))
    (hi : rot.2.Encloses Q (Real.sin (Real.log s.first * (ht p - ht cn)))) :
    (finishBlock b rot pw).Contains Q
      (BSN.dirichletBlockValue (1/2 + I * (ht p : ℂ)) s.first (s.stop-s.first)) := by
  have ends : b.first = s.first ∧ b.stop = s.stop := by
    by_cases hf : fits bound (s.values.map Prod.fst) && fits bound (s.values.map Prod.snd)
    · simp only [pack,hf,ite_true,Option.some.injEq] at hp
      subst b
      exact ⟨rfl,rfl⟩
    · simp [pack,hf] at hp
  have last := Nat.add_sub_of_le hs
  have coeff (k : Nat) (h : k < degree) : s.values[k]!.Contains Q
      (coefficient (ht cn) s.first s.stop k) := by
    simpa only [partialCoefficient,coefficient,last,q_eq,ht] using good.2 k h
  have val := product_ok (phase_ok hc hi) (poly_ok hp hw hx good.1 coeff)
  have err := error (ht cn) (ht p - ht cn) 1 s.first s.stop degree hf
    (fun n hn => unit_spread s.first s.stop n _ hf hn size width) (by norm_num [degree])
  rw [show (ht cn:ℂ) + ((ht p-ht cn:ℝ):ℂ) = (ht p:ℂ) by push_cast; ring] at err
  have radius_bound : radius 1 degree ≤ 2/(degree.factorial:ℝ) := by norm_num [radius,degree]
  have budget : (s.stop-s.first:Nat) * radius 1 degree ≤
      (((2*(s.stop-s.first)*Q+degree.factorial-1)/degree.factorial : Nat) : ℝ)/Q := by
    calc
      _ ≤ ((s.stop-s.first:Nat):ℝ) * (2/(degree.factorial:ℝ)) := by gcongr
      _ = (2*((s.stop-s.first:Nat):ℝ))/(degree.factorial:ℝ) := by ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast q_pos)]
        exact_mod_cast Fx.le_ceilDiv_mul (2*(s.stop-s.first)*Q) (Nat.factorial_pos degree)
  unfold finishBlock
  simp only [ends.1,ends.2]
  unfold BSN.dirichletBlockValue
  rw [last]
  constructor
  · apply Fx.encloses_of_poly val.1 _ budget
    exact (Complex.abs_re_le_norm _).trans err
  · apply Fx.encloses_of_poly val.2 _ budget
    exact (Complex.abs_im_le_norm _).trans err

def rotatePair (left delta anchor : Fx) : Option (Rect × Rect) := do
  let h ← (Fx.ofEncl Q piEncl).map (Fx.divNat 2)
  let cs ← batchCosSin workScale h (Fx.mulExact Q anchor left)
  let step ← Fx.taylorPair Q (2^56) 2 (Fx.mulExact Q anchor delta)
  return (cs,Fx.rotate Q cs step)

private theorem rotate_ok {lo hi cn n : Nat} {a : Fx} {l r : Rect}
    (ha : a.Encloses Q (Real.log n))
    (h : rotatePair (offset lo cn) (offset hi lo) a = some (l,r)) :
    (l.1.Encloses Q (Real.cos (Real.log n*(ht lo-ht cn))) ∧
     l.2.Encloses Q (Real.sin (Real.log n*(ht lo-ht cn)))) ∧
    (r.1.Encloses Q (Real.cos (Real.log n*(ht hi-ht cn))) ∧
     r.2.Encloses Q (Real.sin (Real.log n*(ht hi-ht cn)))) := by
  obtain ⟨H,hH,cs,hcs,step,hstep,he⟩ := by
    simpa only [rotatePair, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using h
  cases he
  have left := batchCosSin_sound (W := workScale) (halfPi_encloses hH)
    (Fx.mulExact_encloses q_pos ha (offset_ok lo cn)) hcs
  have right := Fx.rotate_encloses q_pos left
    (Fx.taylorPair_encloses (Fx.mulExact_encloses q_pos ha (offset_ok hi lo)) hstep)
  rw [show Real.log n*(ht lo-ht cn)+Real.log n*(ht hi-ht lo)=Real.log n*(ht hi-ht cn) by ring] at right
  exact ⟨left,right⟩


def addRect (a b : Rect) : Rect := (a.1.add b.1,a.2.add b.2)

def sumPair (left delta : Fx) (wl wr : WeightVector) (acc : Rect × Rect) :
    List Block → Option (Rect × Rect)
  | [] => some acc
  | b::rest => do
    let (l,r) ← rotatePair left delta b.anchor
    sumPair left delta wl wr (addRect acc.1 (finishBlock b l wl),
      addRect acc.2 (finishBlock b r wr)) rest

def NearHead (p N : Nat) (r : Rect) : Prop :=
  r.Contains Q (BSN.headSumC (1/2+I*(ht p : ℂ)) N)

private theorem extendHead {p n m : Nat} {a b : Rect} (ha : NearHead p n a)
    (hb : b.Contains Q (BSN.dirichletBlockValue (1/2+I*(ht p : ℂ)) n (m-n)))
    (hn : 0 < n) (hm : n ≤ m) : NearHead p m (addRect a b) := by
  unfold NearHead
  rw [BSN.head_add_block _ n (m-n) m (Nat.ble_eq.mpr hn) (Nat.beq_eq.mpr (Nat.add_sub_of_le hm))]
  exact ⟨Fx.add_encloses ha.1 hb.1,Fx.add_encloses ha.2 hb.2⟩

private theorem sum_ok {cn lo hi n last : Nat} {ss : List BlockSpec} {as : List Fx} {ps : List Block}
    {acc res : Rect × Rect} {wl wr : WeightVector}
    (good : BlocksGood cn den workScale degree n last ss)
    (logs : bandAnchors workScale ss = some as) (prepped : prepare ss as = some ps)
    (narrowL : |ht lo-ht cn| ≤ 64) (narrowR : |ht hi-ht cn| ≤ 64)
    (hl : weightVector (offset lo cn) = some wl) (hr : weightVector (offset hi cn) = some wr)
    (hacc : NearHead lo n acc.1 ∧ NearHead hi n acc.2)
    (h : sumPair (offset lo cn) (offset hi lo) wl wr acc ps = some res) :
    NearHead lo last res.1 ∧ NearHead hi last res.2 := by
  induction ss generalizing n as ps acc with
  | nil =>
    simp only [bandAnchors,Option.some.injEq] at logs
    subst as
    simp only [prepare,Option.some.injEq] at prepped
    subst ps
    simp only [sumPair,Option.some.injEq] at h
    subst res
    change n = last at good
    simpa only [good] using hacc
  | cons s ss ih =>
    obtain ⟨seam,pos,hle,size,coeffs,restGood⟩ := good
    subst n
    obtain ⟨a,ha,as',hrest,rfl⟩ := by
      simpa only [bandAnchors,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] using logs
    obtain ⟨b,hb,ps',hp,rfl⟩ := by
      simpa only [prepare,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] using prepped
    have anchor : b.anchor = a := by
      by_cases hf : fits bound (s.values.map Prod.fst) && fits bound (s.values.map Prod.snd)
      · simp only [pack,hf,ite_true,Option.some.injEq] at hb
        subst b
        rfl
      · simp [pack,hf] at hb
    have ha' : a.Encloses Q (Real.log s.first) := by
      obtain ⟨e,he,hfx⟩ := Option.bind_eq_some_iff.mp ha
      exact Fx.ofEncl_encloses q_pos (logNat_encloses he) hfx
    obtain ⟨⟨l,r⟩,hrot,next⟩ := Option.bind_eq_some_iff.mp h
    rw [anchor] at hrot
    have ⟨rl,rr⟩ := rotate_ok ha' hrot
    apply ih restGood hrest hp _ next
    exact ⟨extendHead hacc.1 (finish_ok hb hl (offset_ok lo cn) coeffs pos hle size narrowL rl.1 rl.2) pos hle,
           extendHead hacc.2 (finish_ok hb hr (offset_ok hi cn) coeffs pos hle size narrowR rr.1 rr.2) pos hle⟩

def checkPair (cn lo hi : Nat) (bs : List Block) : Option (Rect × Rect) := do
  let wl ← weightVector (offset lo cn)
  let wr ← weightVector (offset hi cn)
  sumPair (offset lo cn) (offset hi lo) wl wr ((Fx.zero,Fx.zero),(Fx.zero,Fx.zero)) bs

private theorem zeroHead (p : Nat) : NearHead p 1 (Fx.zero,Fx.zero) := by
  simp only [NearHead,BSN.headSumC,Ico_self,sum_empty,Rect.Contains,Complex.zero_re,Complex.zero_im]
  exact ⟨Fx.zero_encloses,Fx.zero_encloses⟩

private theorem narrow {p c : Nat} (h : p ≤ c+64*den ∧ c ≤ p+64*den) : |ht p-ht c| ≤ 64 := by
  rw [ht,ht,sfrac_false_div,sfrac_false_div,← sub_div,abs_div,abs_of_pos (by norm_num [den] : (0:ℝ)<den),
      div_le_iff₀ (by norm_num [den] : (0:ℝ)<den),abs_le]
  obtain ⟨h1,h2⟩ := h
  have u : (p:ℝ) ≤ c+64*(den:ℝ) := by exact_mod_cast h1
  have v : (c:ℝ) ≤ p+64*(den:ℝ) := by exact_mod_cast h2
  constructor <;> linarith

theorem checked {cn lo hi n : Nat} {ss : List BlockSpec} {as : List Fx} {ps : List Block}
    {a b : Rect} (good : BlocksGood cn den workScale degree 1 n ss)
    (logs : bandAnchors workScale ss = some as) (packed : prepare ss as = some ps)
    (hl : lo ≤ cn+64*den ∧ cn ≤ lo+64*den) (hr : hi ≤ cn+64*den ∧ cn ≤ hi+64*den)
    (ok : checkPair cn lo hi ps = some (a,b)) : NearHead lo n a ∧ NearHead hi n b := by
  obtain ⟨wl,hwl,wr,hwr,h⟩ := by simpa only [checkPair,bind,Option.bind_eq_some_iff] using ok
  exact sum_ok (lo := lo) (hi := hi) (acc := ((Fx.zero,Fx.zero),(Fx.zero,Fx.zero))) (res := (a,b)) good logs packed (narrow hl) (narrow hr) hwl hwr ⟨zeroHead _,zeroHead _⟩ h

theorem enclosure {p n : Nat} {r : Rect} {x y : Encl} (h : NearHead p n r)
    (pr : project workScale r = (x,y)) :
    Enclosure.Complex.IsNear (BSN.headSumC (1/2+I*(ht p : ℂ)) n)
      x.neg x.cn x.cd x.rn x.rd y.neg y.cn y.cd y.rn y.rd := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pr
  exact ⟨Fx.toEncl_encloses h.1,Fx.toEncl_encloses h.2⟩

end Buthe.StageTwo.PackedBand
