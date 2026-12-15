import OnlineReachabilityPreservers.BirchSupports

/-! Incidences in a rectangle, and the sublists from an independent set. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
variable {A : Finset V} {B : Finset I} {half : Bool} {k : ℕ}

def cells (rows : I → List V) (A : Finset V) (B : Finset I) : Finset (I × V) :=
  (B ×ˢ A).filter fun t => t.2 ∈ rows t.1

omit [LinearOrder I] in
theorem count (rows : I → List V) (A : Finset V) (B : Finset I) :
    (cells rows A B).card = ∑ i ∈ B, ((rows i).toFinset ∩ A).card := by
  rw [cells,card_filter,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  congr 1
  ext v
  simp [and_comm]

theorem extract [Fintype V] [Fintype I] {S : Finset (I × V)} (ss : ∀ i, (rows i).Nodup)
    (sub : S ⊆ cells rows A B)
    (ok : ∀ e ∈ supports rows half k (cells rows A B), ¬ e ⊆ S) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧ localOrderAdmissible half k kept ∧
      (cells kept A B).card = S.card := by
  let del := pieceIncidences rows Finset.univ \ S
  let kept := erasePieceIncidences rows del
  have entry (i v) (m : v ∈ kept i) : (i,v) ∈ S := by
    obtain ⟨mem,off⟩ := mem_erasePieceIncidences.mp m
    by_contra bad
    exact off (mem_sdiff.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,mem⟩,bad⟩)
  have part := erasePieceIncidences_sublist rows del
  refine ⟨kept,part,avoid ss part entry sub ok,?_⟩
  suffices cells kept A B = S by rw [this]
  ext t
  constructor
  · intro m
    exact entry _ _ (mem_filter.mp m).2
  · intro m
    obtain ⟨rect,mem⟩ := mem_filter.mp (sub m)
    exact mem_filter.mpr ⟨rect, mem_erasePieceIncidences.mpr
      ⟨mem,fun h => (mem_sdiff.mp h).2 m⟩⟩

end OnlineReachabilityPreservers.Birch
