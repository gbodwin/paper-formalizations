import OnlineReachabilityPreservers.HalfBridgeArrivalRepair

/-! Each bridge of size j uses exactly 2j incidences. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
variable {d : ℕ}

theorem size (b : Bridge (Before rows) d) :
    b.cornerIncidences.card = 2*(d+2) := by
  let f (i : Fin (d+1)) : Finset (I × V) :=
    {(b.arc i,b.vertex i.castSucc),(b.arc i,b.vertex i.succ)}
  have apart : (↑(univ : Finset (Fin (d+1))) : Set (Fin (d+1))).PairwiseDisjoint f := by
    intro i _ j _ ne
    have diff : b.arc i ≠ b.arc j := fun eq => ne (b.distinctArcs eq)
    simp [f,diff.symm]
  have two (i : Fin (d+1)) : (f i).card = 2 := by
    have diff : b.vertex i.castSucc ≠ b.vertex i.succ := listBefore_ne (b.arcStep i)
    simp [f,diff]
  have off (v : V) : (b.river,v) ∉ univ.biUnion f := by
    simp [f,b.river_ne_arc]
  have last := listBefore_ne b.riverStep
  unfold Bridge.cornerIncidences
  rw [card_insert_of_notMem (by simp only [mem_insert]; exact not_or.mpr ⟨fun h => last (congrArg Prod.snd h),off _⟩),
    card_insert_of_notMem (off _),card_biUnion apart]
  change (∑ i, (f i).card) + 1 + 1 = _
  simp only [two,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem corners (b : Bridge (Before rows) d) {U : Finset (I × V)}
    (entry : ∀ i v, v ∈ rows i → (i,v) ∈ U) : b.cornerIncidences ⊆ U := by
  unfold Bridge.cornerIncidences
  refine insert_subset (entry _ _ b.riverStep.1) (insert_subset (entry _ _ b.riverStep.2.1) ?_)
  intro t m
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp m
  rcases mem_insert.mp hi with rfl|h
  · exact entry _ _ (b.arcStep i).1
  · rw [mem_singleton.mp h]
    exact entry _ _ (b.arcStep i).2.1

end OnlineReachabilityPreservers.Birch
