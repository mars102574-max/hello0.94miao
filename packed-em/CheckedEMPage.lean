import PackedBand
import Buthe.StageTwo.EndpointPhase
import Buthe.StageTwo.EMTail
import Buthe.StageTwo.BatchReplay

namespace Buthe.StageTwo.CheckedEMPage
open Complex Native Enclosure BSN ZetaWindow SharedBand PackedBand HighEndpoint
set_option maxRecDepth 1024
set_option maxHeartbeats 80000
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2048

private theorem qpos : 0 < Q := by decide
private theorem dpos : 0 < den := by decide

/-- The final Dirichlet frequency multiplies the exact rational EM correction. -/
def powerAt (p n : Nat) : Option Rect := do
  let halfPi ← (Fx.ofEncl Q piEncl).map (Fx.divNat 2)
  let lg ← (logNat n workScale).bind (Fx.ofEncl Q)
  let invRoot ← (invSqrtNat n Q).bind (Fx.ofEncl Q)
  let cs ← batchCosSin workScale halfPi (Fx.mulExact Q (Fx.ofRat false p den Q) lg)
  return (Fx.mulExact Q cs.1 invRoot,(Fx.mulExact Q cs.2 invRoot).neg)

private theorem power_ok {p n : Nat} {v : Rect} (hn : 0 < n)
    (h : powerAt p n = some v) :
    v.Contains Q ((n:ℂ)^(-(1/2+I*(ht p:ℂ)))) := by
  obtain ⟨H,hH,L,⟨l,hl,hL⟩,R,⟨r,hr,hR⟩,cs,hcs,rfl⟩ := by
    simpa only [powerAt,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] using h
  have lg := Fx.ofEncl_encloses qpos (logNat_encloses hl) hL
  have inv := Fx.ofEncl_encloses qpos (invSqrtNat_encloses hr) hR
  have ⟨hc,hs⟩ := batchCosSin_sound (W := workScale) (halfPi_encloses hH)
    (Fx.mulExact_encloses qpos (Fx.ofRat_encloses qpos dpos false (a := p)) lg) hcs
  rw [BSN.cpow_neg_s_mk _ p den n rfl (Nat.ble_eq.mpr hn)]
  exact ⟨by simpa [sfrac_false_div,mul_comm] using Fx.mulExact_encloses qpos hc inv,
         by simpa [sfrac_false_div,mul_comm] using Fx.neg_encloses (Fx.mulExact_encloses qpos hs inv)⟩

def approxAt (p m n : Nat) (head : Rect) : Option Rect := do
  let factor ← powerAt p n
  let (x,y) := EMTail.projected p den n m workScale
  let re ← Fx.ofEncl Q x
  let im ← Fx.ofEncl Q y
  return addRect head (product factor (re,im))

private theorem approx_ok {p m n : Nat} {head z : Rect}
    (hp : 0 < p) (hn : 0 < n) (hm : m ≤ EMTail.table.length)
    (hh : NearHead p n head) (ok : approxAt p m n head = some z) :
    z.Contains Q (zetaApproximant (1/2+I*(ht p:ℂ)) m n) := by
  obtain ⟨factor,hf,re,hr,im,hi,rfl⟩ := by
    simpa only [approxAt,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] using ok
  have tail := EMTail.checked p den n m workScale _ _ hp dpos hm rfl
  have ht : Rect.Contains Q (re,im) (EMTail.analytic (1/2+I*(ht p:ℂ)) n m) :=
    ⟨Fx.ofEncl_encloses qpos tail.1 hr,Fx.ofEncl_encloses qpos tail.2 hi⟩
  have f := power_ok hn hf
  have prod : (product factor (re,im)).Contains Q
      ((n:ℂ)^(-(1/2+I*(PackedBand.ht p:ℂ))) * EMTail.analytic (1/2+I*(PackedBand.ht p:ℂ)) n m) :=
    ⟨Fx.sub_encloses (Fx.mulExact_encloses qpos f.1 ht.1) (Fx.mulExact_encloses qpos f.2 ht.2),
     Fx.add_encloses (Fx.mulExact_encloses qpos f.1 ht.2) (Fx.mulExact_encloses qpos f.2 ht.1)⟩
  rw [zetaApproximant_eq_folded _ m n hn]
  exact ⟨Fx.add_encloses hh.1 prod.1,Fx.add_encloses hh.2 prod.2⟩


def endpoint (p m n : Nat) (head : Rect) : Option Bool := do
  let z ← approxAt p m n head
  let (x,y) := project workScale z
  let v ← rotatedValue p den workScale x y
  if marginOK p den m n (p/den+2*m+3) x y v then some v.neg else none

private theorem endpoint_ok {p m n : Nat} {a : Rect} {neg : Bool}
    (hp : 0 < p) (hn : 0 < n) (hm : m ≤ EMTail.table.length) (ha : NearHead p n a)
    (h : endpoint p m n a = some neg) :
    if neg then Zeta.hardyZ (ht p) < 0 else 0 < Zeta.hardyZ (ht p) := by
  obtain ⟨z,hz,v,hv,last⟩ := by simpa only [endpoint,bind,Option.bind_eq_some_iff] using h
  split at last
  · rename_i margin
    cases last
    have ⟨x,y⟩ := approx_ok hp hn hm ha hz
    have he := Fx.toEncl_encloses x
    have hi := Fx.toEncl_encloses y
    have budget : p + (2*m+2)*den ≤ (p/den+2*m+3)*den := by
      have split := Nat.div_add_mod p den
      have lt := Nat.mod_lt p dpos
      rw [Nat.mul_comm den] at split
      simp only [Nat.add_mul]
      omega
    exact sign_of_grid p den m n _ _ _ _ hp dpos hn budget he hi
      (rotatedValue_sound p den workScale _ _ v _ _ he hi hv) margin
  · contradiction

structure Band where
  cn : Nat
  n : Nat
  blocks : List Block

def Band.Valid (b : Band) : Prop := ∃ ss anchors,
  BlocksGood b.cn den workScale PackedBand.degree 1 b.n ss ∧
  bandAnchors workScale ss = some anchors ∧ prepare ss anchors = some b.blocks

def pairSigns (band : Band) (m : Nat) (box : Bracket) : Option (Bool × Bool) := do
  let (l,r) ← checkPair band.cn box.lo box.hi band.blocks
  let ls ← endpoint box.lo m band.n l
  let rs ← endpoint box.hi m band.n r
  return (ls,rs)

def signedPair (band : Band) (m : Nat) (box : Bracket) : Bool :=
  decide (0 < box.lo ∧ box.lo < box.hi ∧ 0 < band.n ∧ m ≤ EMTail.table.length ∧
    (box.lo ≤ band.cn+64*den ∧ band.cn ≤ box.lo+64*den) ∧
    (box.hi ≤ band.cn+64*den ∧ band.cn ≤ box.hi+64*den)) &&
  match pairSigns band m box with
  | some (l,r) => l != r
  | none => false

theorem signedPair_sound {band : Band} {m : Nat} {box : Bracket} (valid : band.Valid)
    (ok : signedPair band m box = true) : HasZero box := by
  rcases box with ⟨lo,hi⟩
  obtain ⟨ss,as,good,logs,packed⟩ := valid
  obtain ⟨bounds,signs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp,ord,hn,hm,nl,nr⟩ := of_decide_eq_true bounds
  cases h : pairSigns band m ⟨lo,hi⟩ with
  | none => simp only [h, Bool.false_eq_true] at signs
  | some val =>
    rcases val with ⟨ls,rs⟩
    obtain ⟨⟨a,b⟩,hpair,l,hl,r,hr,eq⟩ := by
      simpa only [pairSigns,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] using h
    cases eq
    have ⟨left,right⟩ := checked good logs packed nl nr hpair
    have leftSign := endpoint_ok hp hn hm left hl
    have rightSign := endpoint_ok (Nat.lt_trans hp ord) hn hm right hr
    apply HighEndpoint.hasZero_of_grid_signs lo hi (Nat.ble_eq.mpr ord.le)
    cases ls <;> cases rs
    · simp [h] at signs
    · exact mul_neg_of_pos_of_neg leftSign rightSign
    · exact mul_neg_of_neg_of_pos leftSign rightSign
    · simp [h] at signs

/-- The frozen list is checked in order, using the selected authenticated band for each row. -/
def checkPage (bands : List Band) : List Bracket → List (Nat × Nat) → Bool
  | [], [] => true
  | box::boxes, (i,m)::tags =>
    match bands[i]? with
    | none => false
    | some b => signedPair b m box && checkPage bands boxes tags
  | _, _ => false

theorem checkPage_sound (bands : List Band) (valid : ∀ b ∈ bands, b.Valid)
    (boxes : List Bracket) (tags : List (Nat × Nat)) (ok : checkPage bands boxes tags = true) :
    ∀ b ∈ boxes, HasZero b := by
  induction boxes generalizing tags with
  | nil => simp
  | cons a xs ih =>
    cases tags with
    | nil => contradiction
    | cons tag ts =>
      rcases tag with ⟨i,m⟩
      simp only [checkPage] at ok
      split at ok
      · contradiction
      · rename_i b hb
        obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨signedPair_sound (valid b (List.mem_of_getElem? hb)) ha,ih ts hs⟩

#print axioms checkPage_sound
end Buthe.StageTwo.CheckedEMPage
