import OnlineReachabilityPreservers.BeaconBack

/-! Avoid reserved rows and vertices when choosing the second step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon
open Finset
open Arc (exception later interval Clear)
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] {p h D L : ℕ} {rows : Fin p → List V}
  {i : Fin p} {y : V}

private theorem avoid {U : Type*} [DecidableEq U] (f : Fin (L+h) ↪ U)
    (S : Finset U) (small : S.card ≤ h) :
    ∃ g : Fin L ↪ U, ∀ k, g k ∉ S ∧ ∃ a, g k = f a := by
  let A := univ.image f
  have size : L ≤ (A \ S).card := by
    have b : A.card ≤ (A \ S).card + S.card := card_le_card_sdiff_add_card
    have eq : A.card = L+h := by
      unfold A
      rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin L) (β := ↥(A \ S)) (by simpa using size)
  refine ⟨e.trans (Function.Embedding.subtype _),fun k => ?_⟩
  obtain ⟨m,out⟩ := mem_sdiff.mp (e k).property
  obtain ⟨a,_,eq⟩ := mem_image.mp m
  exact ⟨out,a,eq.symm⟩

theorem choose (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (big : D+h+1 ≤ (later rows (L+h) i y).card) (B : Finset (Fin p)) (cost : B.card ≤ h)
    (S : Finset V) (low : S.card ≤ h) :
    ∃ g : Fin D ↪ Fin p, ∀ k, g k ∉ B ∧ i < g k ∧ Clear rows i (g k) y ∧
      ∃ u : Fin L ↪ V, ∀ l, u l ∉ S ∧ Before rows (g k) y (u l) := by
  obtain ⟨E,small,ok⟩ := exception free i y
  let A := later rows (L+h) i y \ (B ∪ E)
  have size : D ≤ A.card := by
    have b : (later rows (L+h) i y).card ≤ A.card+(B ∪ E).card := card_le_card_sdiff_add_card
    have := card_union_le B E
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥A) (by simpa using size)
  refine ⟨f.trans (Function.Embedding.subtype _),fun k => ?_⟩
  obtain ⟨m,out⟩ := mem_sdiff.mp (f k).property
  simp only [mem_union,not_or] at out
  obtain ⟨good,lt⟩ := mem_filter.mp m
  let j := (f k).val
  have hit : y ∈ (rows j).take ((rows j).length-(L+h)) := (mem_filter.mp good).2
  have mem : y ∈ rows j := List.mem_of_mem_take hit
  have bound := (List.mem_take_iff_idxOf_lt mem).mp hit
  obtain ⟨u,e⟩ := interval (S := L+h) (rows j) (ss _)
    (a := (rows j).idxOf y + 1) (by omega)
  obtain ⟨v,goodV⟩ := avoid u S low
  refine ⟨out.1,lt,ok j lt out.2,v,fun l => ?_⟩
  obtain ⟨outside,q,eq⟩ := goodV l
  refine ⟨outside,?_⟩
  change Before rows j y (v l)
  rw [eq]
  exact ⟨mem,(e q).1,by rw [(e q).2]; omega⟩

end OnlineReachabilityPreservers.Detour.Beacon
