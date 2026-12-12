import OnlineReachabilityPreservers.InteriorTerminals

/-! Choose the later row by testing the original lists. Every successor
avoids every row of the return, so none of its possible predecessors
needs to be removed on account of the return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset Arc
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] {p h D L : ℕ} {rows kept : Fin p → List V}
  {i : Fin p} {y : V}

theorem choices (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) 6)
    (big : D+h+1 ≤ (later kept L i y).card)
    (l : List (Fin p)) (short : l.length ≤ h) (early : ∀ r ∈ l, r < i) :
    ∃ g : Fin D ↪ Fin p, ∀ k, i < g k ∧ Clear rows i (g k) y ∧
      (∀ v, Before rows (g k) y v → ∀ r ∈ l, v ∉ rows r) ∧
      ∃ u : Fin L ↪ V, ∀ t, Before kept (g k) y (u t) := by
  choose E small ok using fun r => exception free r y
  let B := l.toFinset.biUnion E
  have cost : B.card ≤ h := (card_biUnion_le_card_mul _ E 1 fun r _ => small r).trans
    (by simpa using (List.toFinset_card_le _).trans short)
  let A := later kept L i y \ (B ∪ E i)
  have size : D ≤ A.card := by
    have b : (later kept L i y).card ≤ A.card+(B ∪ E i).card := card_le_card_sdiff_add_card
    have := card_union_le B (E i)
    have := small i
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥A) (by simpa using size)
  refine ⟨f.trans (Function.Embedding.subtype _),fun k => ?_⟩
  obtain ⟨m,out⟩ := mem_sdiff.mp (f k).property
  simp only [mem_union,not_or] at out
  obtain ⟨good,lt⟩ := mem_filter.mp m
  let j := (f k).val
  have hit : y ∈ (kept j).take ((kept j).length-L) := (mem_filter.mp good).2
  have mem : y ∈ kept j := List.mem_of_mem_take hit
  have len := (List.mem_take_iff_idxOf_lt mem).mp hit
  obtain ⟨u,e⟩ := interval (S := L) (kept j) ((sub j).nodup (ss _))
    (a := (kept j).idxOf y + 1) (by omega)
  refine ⟨lt,ok i j lt out.2,?_,u,fun t => ⟨mem,(e t).1,show (kept j).idxOf y <
    (kept j).idxOf (u t) by rw [(e t).2]; omega⟩⟩
  intro v step r mr
  exact ok r _ ((early _ mr).trans lt)
    (fun bad => out.1 (mem_biUnion.mpr ⟨r,List.mem_toFinset.mpr mr,bad⟩)) step

end OnlineReachabilityPreservers.Detour.Interior
