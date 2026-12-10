import Buthe.StageTwo.BandHeadTactic
import Buthe.StageTwo.EndpointPhase
import Buthe.StageTwo.EMTail
import Buthe.StageTwo.BatchReplay
import Buthe.StageTwo.BandTactic

namespace Buthe.StageTwo.HighEndpoint

open Lean Meta Elab Tactic BSN Enclosure
open Complex Set ZetaWindow

register_option hello094.fixedEMTail : Bool := {
  defValue := false
  descr := "Use the experimental kernel-checked fixed-point EM tail."
}

initialize registerTraceClass `hello094.emTail

private meta def literalEnclosure (v : RNear) : Expr :=
  mkAppN (mkConst ``Native.Encl.mk) #[toExpr v.neg, natLitShared v.cn, natLitShared v.cd,
    natLitShared v.rn, natLitShared v.rd]

private meta def tailApprox (tn td N M W : Nat) (t : Expr) (fixed : Bool) : MetaM (Option CNamed) := do
  if M > EMTail.table.length then return none
  let (x,y) := if fixed then EMTail.fixedProjected tn td N M W else EMTail.projected tn td N M W
  let wrap (v : Native.Encl) : RNear :=
    { x := default, proof := default, neg := v.neg, cn := v.cn, cd := v.cd, rn := v.rn, rd := v.rd }
  let (re,im) := (wrap x, wrap y)
  let ex := literalEnclosure re
  let ey := literalEnclosure im
  let mut pr := mkAppN (mkConst (if fixed then ``EMTail.fixedChecked else ``EMTail.checked))
    #[natLitShared tn, natLitShared td, natLitShared N, natLitShared M, natLitShared W, ex, ey]
  for _ in [:3] do
    let .forallE _ goal _ _ ← whnf (← inferType pr) | throwError "invalid EM tail side condition"
    pr := mkApp pr (← mkDecideProof goal)
  pr := mkApp pr (← mkEqRefl (← mkAppM ``Prod.mk #[ex,ey]))
  let ht := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) t
  let s ← mkSNamed t ht false tn td
  let named := mkApp3 (mkConst ``EMTail.analytic) s.z (natLitShared N) (natLitShared M)
  return some (← cnamedCheckpoint (← mkCNamed named pr re im))

private meta def rotateApprox (tn td W : Nat) (z : CNamed) : MetaM (Option RNear) := do
  let data (v : RNear) : Native.Encl := ⟨v.neg, v.cn, v.cd, v.rn, v.rd⟩
  let some v := rotatedValue tn td W (data z.re) (data z.im) | return none
  let enc := mkAppN (mkConst ``Native.Encl.mk)
    #[toExpr v.neg, natLitShared v.cn, natLitShared v.cd, natLitShared v.rn, natLitShared v.rd]
  let proof := mkAppN (mkConst ``rotatedValue_sound)
    #[natLitShared tn, natLitShared td, natLitShared W, literalEnclosure z.re, literalEnclosure z.im,
      enc, z.re.x, z.im.x, z.re.proof, z.im.proof, ← mkEqRefl (← mkAppM ``Option.some #[enc])]
  return some { x := default, proof, neg := v.neg, cn := v.cn, cd := v.cd, rn := v.rn, rd := v.rd }

/-- Both the working precision and the truncation are proposals. The strict
    margin, phase error and every term of the finite sum are kernel checked. -/
private meta def evidenceWithHeadAt (tn td M N D : ℕ) (head : Option CNamed) (fixed : Bool) :
    TacticM (CNamed × RNear) := do
  let t := sfracExpr false tn td
  let ht := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) t
  let approx ← mkZetaApproxWithParts t ht tn td M N D head
    (← tailApprox tn td N M (D*1024) t fixed)
  let z ← cnamedCheckpoint approx
  let v ← match ← rotateApprox tn td (D*1024) z with
    | some checked => pure checked
    | none => do
      let theta ← mkThetaNamed t ht tn td 2 0 D
      cachedNear (subNear (← mulNear (← mkCosImageNear theta D) z.re)
        (← mulNear (← mkSinImageNear theta D) z.im))
  let B := tn / td + 2*M + 3
  let data (r : RNear) : Native.Encl := ⟨r.neg, r.cn, r.cd, r.rn, r.rd⟩
  unless marginOK tn td M N B (data z.re) (data z.im) (data v) do
    throwError "strict endpoint margin failed at {tn}/{td}"
  return (z, v)

private meta def evidenceWithHead (tn td M N D : ℕ) (head : Option CNamed) :
    TacticM (CNamed × RNear) := do
  evidenceWithHeadAt tn td M N D head (hello094.fixedEMTail.get (← getOptions))

private meta def endpointEvidence (tn td M N D : ℕ) (band : Option (Nat × Nat))
    (cache : SharedBand.BandCache) : TacticM (CNamed × RNear) := do
  let head ← match band with
    | none => pure none
    | some (center,order) => do
      match ← SharedBand.aggregateHead? tn center td (D*1024) order N cache with
      | some v => pure (some v)
      | none => pure (some (← SharedBand.headEnclosure tn center td (D*1024) order N))
  evidenceWithHead tn td M N D head

private meta def endpointSign (tn td M N D : ℕ) (band : Option (Nat × Nat))
    (cache : SharedBand.BandCache) : TacticM (Bool × Expr) := do
  let (z, v) ← endpointEvidence tn td M N D band cache
  let B := tn / td + 2*M + 3
  let mut result := mkAppN (mkConst ``sign_of_grid)
    #[natLitShared tn, natLitShared td, natLitShared M, natLitShared N, natLitShared B,
      literalEnclosure z.re, literalEnclosure z.im, literalEnclosure v]
  for _ in [:4] do
    let .forallE _ check _ _ ← whnf (← inferType result) | throwError "missing integer bound"
    result := mkApp result (← mkDecideProof check)
  return (v.neg, mkAppN result #[z.re.proof, z.im.proof, v.proof, BSN.reflBoolTrue])

/-- Existing witness objects refer to this theorem by its private module name. -/
private theorem bracket_of_grid_signs (lo hi : ℕ) (ordered : Nat.ble lo hi = true)
    (opposite : Zeta.hardyZ (sfrac false lo 1208925819614629174706176) *
      Zeta.hardyZ (sfrac false hi 1208925819614629174706176) < 0) : HasZero ⟨lo,hi⟩ :=
  hasZero_of_grid_signs lo hi ordered opposite

private meta def certifyBox (lo hi order n d : Nat) (band : Option (Nat × Nat)) : TacticM Unit := do
  let denom := 2^80
  let cache ← IO.mkRef none
  let (ls, lp) ← endpointSign lo denom order n d band cache
  let (rs, rp) ← endpointSign hi denom order n d band cache
  if ls == rs then throwError "the two certified endpoint signs agree"
  let opposite ← mkAppM (if ls then ``mul_neg_of_neg_of_pos else ``mul_neg_of_pos_of_neg) #[lp, rp]
  let result := mkAppN (mkConst ``bracket_of_grid_signs)
    #[natLitShared lo, natLitShared hi, BSN.reflBoolTrue, opposite]
  liftMetaFinishingTactic (·.assign result)

elab "q80_high_em " lo:num hi:num " terms " order:num " cutoff " n:num " scale " d:num : tactic =>
  certifyBox lo.getNat hi.getNat order.getNat n.getNat d.getNat none

elab "q80_band_em " lo:num hi:num " center " center:num " degree " k:num
    " terms " order:num " cutoff " n:num " scale " d:num : tactic =>
  certifyBox lo.getNat hi.getNat order.getNat n.getNat d.getNat (some (center.getNat,k.getNat))

/-- Keep the issued coordinates fixed. Roll back a failed proposal before
    increasing arithmetic precision, then the EM truncation if necessary. -/
elab "q80_window_em " lo:num hi:num " center " cn:num " degree " k:num
    " terms " order:num " cutoff " n:num : tactic => do
  let small := n.getNat ≤ 256
  let band := if small then none else some (cn.getNat, k.getNat)
  let trials := [(n.getNat, if small then 50 else 70), (n.getNat, 95), (2*n.getNat, 100)]
  let saved ← saveState
  let mut lastError := m!""
  for (lastN, digits) in trials do
    try
      certifyBox lo.getNat hi.getNat order.getNat lastN (10^digits) band
      return
    catch ex =>
      if ex.isInterrupt then throw ex
      lastError := ex.toMessageData
      saved.restore
  throwError "Q80 [{lo}, {hi}]: all endpoint proposals failed (last cutoff {2*n.getNat}): {lastError}"

private meta def sealEndpoint (tn td M N : ℕ) (z : CNamed) (v : RNear) :
    TacticM (Expr × Expr × Bool) := do
  let data := mkAppN (mkConst ``Endpoint.mk) #[natLitShared tn, natLitShared M, natLitShared N,
    natLitShared (tn / td + 2*M + 3), literalEnclosure z.re, literalEnclosure z.im, literalEnclosure v]
  let proof ← mkAppM ``And.intro #[z.re.proof, ← mkAppM ``And.intro #[z.im.proof, v.proof]]
  let sealed ← mkAuxLemma [] (mkApp (mkConst ``Endpoint.HasEnclosures) data) proof
  return (data, mkConst sealed, v.neg)

/-- Attach the existing tail, phase and strict sign checks to a separately proved finite sum. -/
meta def endpointWithHead (tn td M N D : ℕ) (head : CNamed) :
    TacticM (Expr × Expr × Bool) := do
  let (z,v) ← evidenceWithHead tn td M N D (some head)
  sealEndpoint tn td M N z v

private meta def batchEndpoint (tn td M N D : ℕ) (band : Option (Nat × Nat))
    (cache : SharedBand.BandCache) : TacticM (Expr × Expr × Bool) := do
  let (z,v) ← endpointEvidence tn td M N D band cache
  sealEndpoint tn td M N z v

private meta def batchPairAt (lo hi m n leftDigits rightDigits : Nat)
    (band : Option (Nat × Nat)) (cache : SharedBand.BandCache) :
    TacticM (Expr × Expr × Expr) := do
  let (l,hl,ls) ← batchEndpoint lo (2^80) m n (10^leftDigits) band cache
  let (r,hr,rs) ← batchEndpoint hi (2^80) m n (10^rightDigits) band cache
  if ls == rs then throwError "equal certified signs"
  return (← mkAppM ``Prod.mk #[l,r], hl, hr)

private meta def batchPair (lo hi cn k m n : Nat) (cache : SharedBand.BandCache) :
    TacticM (Expr × Expr × Expr) := do
  let band := if n ≤ 256 then none else some (cn,k)
  let saved ← saveState
  let mut last := m!""
  for (lastN,digits) in [(n, if n ≤ 256 then 50 else 70), (n,95), (2*n,100)] do
    try
      return ← batchPairAt lo hi m lastN digits digits band cache
    catch ex =>
      if ex.isInterrupt then throw ex
      last := ex.toMessageData
      saved.restore
  throwError "Q80 [{lo}, {hi}]: {last}"

declare_syntax_cat q80BatchRow
syntax "(" num "," num "," num "," num "," num "," num ")" : q80BatchRow
syntax "(" num "," num "," num "," num "," num "," num "," num "," num ")" : q80BatchRow

/-- Bind independently enclosed endpoint pairs to the actual frozen box list. -/
meta def finishRows (boxes : Expr) (pairs : Array Expr) (proofs : Array (Expr × Expr)) :
    TacticM Unit := do
  let e := mkConst ``Endpoint
  let rows ← mkListLit (mkApp2 (mkConst ``Prod [.zero,.zero]) e e) pairs.toList
  let mut proof := mkConst ``True.intro
  for (hl,hr) in proofs.reverse do
    proof ← mkAppM ``And.intro #[hl, ← mkAppM ``And.intro #[hr,proof]]
  let result := mkAppN (mkConst ``checkRows_sound) #[boxes,rows,proof,BSN.reflBoolTrue]
  liftMetaFinishingTactic (·.assign result)

/-- Inputs are Q80 endpoints, centre, degree, order and cutoff. The frozen box list is
    independently defined by the package. A single reduction binds every proposal
    to that list and checks every strict sign margin. -/
elab "q80_window_batch " boxes:term " => " "[" specs:q80BatchRow,* "]" : tactic => do
  let goalBoxes ← Elab.Term.elabTerm boxes (some (mkApp (mkConst ``List [1]) (mkConst ``Bracket)))
  let mut pairs := #[]
  let mut proofs := #[]
  let cache ← IO.mkRef none
  for spec in specs.getElems do
    let (pair, hl, hr) ← match spec with
      | `(q80BatchRow| ($lo:num, $hi:num, $c:num, $k:num, $m:num, $n:num, $ld:num, $rd:num)) => do
        let band := if n.getNat ≤ 256 then none else some (c.getNat, k.getNat)
        batchPairAt lo.getNat hi.getNat m.getNat n.getNat ld.getNat rd.getNat band cache
      | `(q80BatchRow| ($lo:num, $hi:num, $c:num, $k:num, $m:num, $n:num)) =>
        batchPair lo.getNat hi.getNat c.getNat k.getNat m.getNat n.getNat cache
      | _ => throwErrorAt spec "invalid Q80 batch row"
    pairs := pairs.push pair
    proofs := proofs.push (hl,hr)
  finishRows goalBoxes pairs proofs

end Buthe.StageTwo.HighEndpoint
