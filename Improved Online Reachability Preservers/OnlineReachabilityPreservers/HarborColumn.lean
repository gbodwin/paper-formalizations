import OnlineReachabilityPreservers.HarborRecover

/-! Each earlier row can conflict with only one later row at a vertex.
Consequently at most one row beyond the first 2T can lack T clear predecessors. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Harbor
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {p T : ℕ} {V : Type*} [DecidableEq V] {rows : Fin p → List V}

open scoped Classical in
noncomputable def pool (rows : Fin p → List V) (z : V) (j : Fin p) :=
  univ.filter fun c => z ∈ rows c ∧ c < j ∧ Arc.Clear rows c j z

open scoped Classical in
noncomputable def poor (rows : Fin p → List V) (T : ℕ) (z : V) :=
  univ.filter fun j => z ∈ rows j ∧ (pool rows z j).card < T

theorem column (free : HalfBridgeFree (Before rows) 6) (z : V) :
    (poor rows T z).card ≤ 2*T+1 := by
  classical
  let B := poor rows T z
  by_cases hit : B.Nonempty
  · let j := B.max' hit
    have mj : j ∈ B := max'_mem _ _
    by_cases more : (B.erase j).Nonempty
    · let k := (B.erase j).max' more
      have mk : k ∈ B.erase j := max'_mem _ _
      have ne := (mem_erase.mp mk).1
      have sub : (B.erase j).erase k ⊆ pool rows z j ∪ pool rows z k := by
        intro c hc
        obtain ⟨ck,m⟩ := mem_erase.mp hc
        obtain ⟨cj,b⟩ := mem_erase.mp m
        have on := (mem_filter.mp (show c ∈ poor rows T z from b)).2.1
        obtain ⟨E,small,ok⟩ := Arc.exception free c z
        have lj : c < j := lt_of_le_of_ne (le_max' _ _ b) cj
        have lk : c < k := lt_of_le_of_ne (le_max' _ _ m) ck
        by_cases e : j ∈ E
        · have off : k ∉ E := fun a => ne (card_le_one.mp small k a j e)
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,on,lk,ok k lk off⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,on,lj,ok j lj e⟩)
      have bound := (card_le_card sub).trans (card_union_le ..)
      have a := (mem_filter.mp (show j ∈ poor rows T z from mj)).2.2
      have b := (mem_filter.mp (show k ∈ poor rows T z from (mem_erase.mp mk).2)).2.2
      change B.card ≤ _
      rw [card_erase_of_mem mk,card_erase_of_mem mj] at bound
      omega
    have zero := not_nonempty_iff_eq_empty.mp more
    have eq := card_erase_add_one mj
    rw [zero,card_empty] at eq
    change B.card ≤ _
    omega
  simp [show poor rows T z = ∅ from not_nonempty_iff_eq_empty.mp hit]

end OnlineReachabilityPreservers.Detour.Harbor
