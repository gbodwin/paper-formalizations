import OnlineReachabilityPreservers.ZoneBerylPurge

/-! A vertex has at most 2T+1 poor rows inside any reserve. This restricts the column argument of Harbor.column to reserved predecessors. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open scoped Classical
variable {C : Finset (Fin p)} {T : ℕ}

noncomputable def pool (rows : Fin p → List (Fin n)) (C : Finset (Fin p)) (z : Fin n) (j : Fin p) :=
  C.filter fun c => z ∈ rows c ∧ c < j ∧ Arc.Clear rows c j z

noncomputable def poor (rows : Fin p → List (Fin n)) (C : Finset (Fin p)) (T : ℕ) (z : Fin n) :=
  C.filter fun j => z ∈ rows j ∧ (pool rows C z j).card < T

theorem column (free : HalfBridgeFree (Before rows) 6) (z : Fin n) :
    (poor rows C T z).card ≤ 2*T+1 := by
  classical
  let B := poor rows C T z
  by_cases hit : B.Nonempty
  · let j := B.max' hit
    have mj : j ∈ B := max'_mem _ _
    by_cases more : (B.erase j).Nonempty
    · let k := (B.erase j).max' more
      have mk : k ∈ B.erase j := max'_mem _ _
      have ne := (mem_erase.mp mk).1
      have sub : (B.erase j).erase k ⊆ pool rows C z j ∪ pool rows C z k := by
        intro c hc
        obtain ⟨ck,m⟩ := mem_erase.mp hc
        obtain ⟨cj,b⟩ := mem_erase.mp m
        have on := (mem_filter.mp (show c ∈ poor rows C T z from b)).2.1
        obtain ⟨E,small,ok⟩ := Arc.exception free c z
        have lj : c < j := lt_of_le_of_ne (le_max' _ _ b) cj
        have lk : c < k := lt_of_le_of_ne (le_max' _ _ m) ck
        by_cases e : j ∈ E
        · have off : k ∉ E := fun a => ne (card_le_one.mp small k a j e)
          exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp b).1,on,lk,ok k lk off⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp b).1,on,lj,ok j lj e⟩)
      have bound := (card_le_card sub).trans (card_union_le ..)
      have a := (mem_filter.mp (show j ∈ poor rows C T z from mj)).2.2
      have b := (mem_filter.mp (show k ∈ poor rows C T z from (mem_erase.mp mk).2)).2.2
      change B.card ≤ _
      rw [card_erase_of_mem mk,card_erase_of_mem mj] at bound
      omega
    have zero := not_nonempty_iff_eq_empty.mp more
    have eq := card_erase_add_one mj
    rw [zero,card_empty] at eq
    change B.card ≤ _
    omega
  simp [show poor rows C T z = ∅ from not_nonempty_iff_eq_empty.mp hit]

end OnlineReachabilityPreservers.Detour.Beryl
