import Init

namespace Buthe.StageTwo

/-- `roots` enumerates the zeros in the window with each occurrence repeated
    by its order of vanishing. The application must establish this interpretation. -/
structure Isolated (inside : Box → Point → Prop) (onLine : Point → Prop)
    (boxes : List Box) (roots : List Point) : Prop where
  simple : roots.Nodup
  count : roots.length = boxes.length
  covers : ∀ z ∈ roots, onLine z ∧ ∃ b ∈ boxes, inside b z
  unique : ∀ b ∈ boxes, ∃ z, z ∈ roots ∧ inside b z ∧
    ∀ w ∈ roots, inside b w → w = z

/-- Specialized constructive transports keep the counting proof free of axioms,
    including when the point type has no decidable equality. -/
private theorem memCases {x a : α} {xs : List α} (h : x ∈ a :: xs) : x = a ∨ x ∈ xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ hx => exact .inr hx

private theorem moveMember {xs ys : List α} (p : xs.Perm ys) {x : α} :
    x ∈ xs → x ∈ ys := by
  induction p with
  | nil => exact id
  | cons a _ ih =>
    intro h
    cases h with
    | head => exact .head _
    | tail _ hx => exact .tail _ (ih hx)
  | swap a b t =>
    intro h
    cases h with
    | head => exact .tail _ (.head _)
    | tail _ hx =>
      cases hx with
      | head => exact .head _
      | tail _ ht => exact .tail _ (.tail _ ht)
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

private theorem moveLength {xs ys : List α} (p : xs.Perm ys) : xs.length = ys.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | swap => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem moveNodup {xs ys : List α} (p : xs.Perm ys) : xs.Nodup → ys.Nodup := by
  induction p with
  | nil => exact id
  | cons a p ih =>
    intro h
    cases h with
    | cons prior tail =>
      exact .cons (fun z hz => prior z (moveMember p.symm hz)) (ih tail)
  | swap a b xs =>
    intro h
    cases h with
    | cons hb ha =>
      cases ha with
      | cons haTail hxs =>
        apply List.Pairwise.cons
        · intro z hz
          cases hz with
          | head => exact fun e => hb _ (.head _) e.symm
          | tail _ hmem => exact haTail _ hmem
        · exact .cons (fun z hz => hb z (.tail _ hz)) hxs
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

/-- A zero in every disjoint bracket and an upper bound on the count with
    multiplicity exhaust all available occurrences. This also proves simplicity. -/
theorem isolate_of_upper_bound {inside : Box → Point → Prop} {onLine : Point → Prop}
    {boxes : List Box} {roots : List Point}
    (separate : boxes.Pairwise fun b c => ∀ z, inside b z → inside c z → False)
    (witness : ∀ b ∈ boxes, ∃ z, z ∈ roots ∧ inside b z ∧ onLine z)
    (upper : roots.length ≤ boxes.length) : Isolated inside onLine boxes roots := by
  induction boxes generalizing roots with
  | nil =>
    cases roots with
    | nil =>
      refine ⟨.nil, rfl, ?_, ?_⟩ <;> intro _ h <;> cases h
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ upper)
  | cons b bs ih =>
    obtain ⟨z, hz, hzIn, hzLine⟩ := witness b (.head _)
    obtain ⟨left, right, split⟩ := List.append_of_mem hz
    let rest := left ++ right
    have moved : roots.Perm (z :: rest) := split ▸ List.perm_middle
    have hlen : rest.length ≤ bs.length := by
      rw [moveLength moved] at upper
      exact Nat.le_of_succ_le_succ upper
    have sep := (List.pairwise_cons.mp separate).1
    have restWitness : ∀ c ∈ bs, ∃ w, w ∈ rest ∧ inside c w ∧ onLine w := by
      intro c hc
      obtain ⟨w, hw, hwIn, hwLine⟩ := witness c (.tail _ hc)
      have ne : w ≠ z := fun e => sep c hc z hzIn (e ▸ hwIn)
      cases memCases (moveMember moved hw) with
      | inl e => exact False.elim (ne e)
      | inr member => exact ⟨w, member, hwIn, hwLine⟩
    have tail := ih (List.pairwise_cons.mp separate).2 restWitness hlen
    have excluded (w : Point) (hw : w ∈ rest) : ¬ inside b w := by
      obtain ⟨c, hc, hcw⟩ := (tail.covers w hw).2
      exact fun hbw => sep c hc w hbw hcw
    have nodupCons : (z :: rest).Nodup :=
      .cons (fun w hw e => excluded w hw (e ▸ hzIn)) tail.simple
    refine ⟨moveNodup moved.symm nodupCons, (moveLength moved).trans (congrArg Nat.succ tail.count), ?_, ?_⟩
    · intro w hw
      cases memCases (moveMember moved hw) with
      | inl he => exact he ▸ ⟨hzLine, b, .head _, hzIn⟩
      | inr he =>
        obtain ⟨line, c, hc, hcw⟩ := tail.covers w he
        exact ⟨line, c, .tail _ hc, hcw⟩
    · intro c hc
      cases memCases hc with
      | inl he =>
        subst c
        refine ⟨z, hz, hzIn, ?_⟩
        intro w hw hbw
        cases memCases (moveMember moved hw) with
        | inl he => exact he
        | inr hr => exact False.elim (excluded w hr hbw)
      | inr hc =>
        obtain ⟨v, hv, hcv, alone⟩ := tail.unique c hc
        refine ⟨v, moveMember moved.symm (.tail _ hv), hcv, ?_⟩
        intro w hw hcw
        cases memCases (moveMember moved hw) with
        | inl he => exact False.elim (sep c hc z hzIn (he ▸ hcw))
        | inr he => exact alone w he hcw

end Buthe.StageTwo
