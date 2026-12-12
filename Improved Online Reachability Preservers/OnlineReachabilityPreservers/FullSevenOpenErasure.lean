import OnlineReachabilityPreservers.FullSevenOpenKeys
import OnlineReachabilityPreservers.FullSevenHeavyCleaning

/-! Break all originally open triangles at a cost of at most two fifths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset OpenTurn
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

theorem fullSeven_open_erasure (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) :
    ∃ D : Finset (Fin p × Fin n), OriginalCenter rows (erasePieceIncidences rows D) ∧
      5*(pieceIncidences rows univ ∩ D).card ≤ 2*∑ i, (rows i).length := by
  classical
  obtain ⟨F,spec⟩ := exists_forced rows free
  let U := pieceIncidences rows univ
  let c := scheme rows F
  have inside : c.active ⊆ U := by
    intro t ht
    have h : Eligible rows F t := (mem_filter.mp ht).2
    exact mem_pieceIncidences.mpr ⟨mem_univ _,h.2.1⟩
  have dest : ∀ t ∈ c.active, c.dest t ∈ U := by
    intro t ht
    have h : Eligible rows F t := (mem_filter.mp ht).2
    exact mem_pieceIncidences.mpr ⟨mem_univ _,h.2.2.1⟩
  obtain ⟨σ,D,cost,hit⟩ := c.exists_erasure U inside dest
  refine ⟨D,?_,(Nat.mul_le_mul_left 5 (card_le_card inter_subset_right)).trans
    (cost.trans_eq (congrArg (2*·) (pieceIncidences_card ss univ)))⟩
  have paid {T P Q y x z} (h : OpenTurn.Open rows T P Q y x z)
      (assigned : Forced rows F T P Q) (marked : σ (some (cycleKey T P Q)) = color rows F T P Q) :
      (T,y) ∈ D ∨ (P,y) ∈ D := by
    have a := assigned y h.corner
    have ok : Eligible rows F (T,y) := by
      unfold Eligible
      rw [a]
      exact ⟨h.tp,h.corner⟩
    have on : (T,y) ∈ c.active := mem_filter.mpr ⟨mem_univ _,ok⟩
    have m : c.mark σ (T,y) := by
      simpa only [Choices.mark,c,scheme,key,ok,ite_true,a] using marked
    simpa only [c,scheme,a] using hit _ on m
  intro P Q T y x z pq pt qt u v w
  by_contra! missed
  have lift {i s t} (e : Before (erasePieceIncidences rows D) i s t) : Before rows i s t :=
    listBefore_of_sublist (ss i) (erasePieceIncidences_sublist rows D i) e
  have h : OpenTurn.Open rows T P Q y x z :=
    ⟨pt.symm,qt.symm,pq,lift u,lift v,lift w,missed.2.1,missed.2.2,missed.1⟩
  rcases colors rows F h.tp (spec h) (spec h.rot) (spec h.rot.rot)
      (σ (some (cycleKey T P Q))) with a|b|d
  · exact (paid h a.1 a.2).elim (mem_erasePieceIncidences.mp w.2.1).2
      (mem_erasePieceIncidences.mp u.1).2
  · have m := b.2
    rw [← rotate_key T P Q] at m
    exact (paid h.rot b.1 m).elim (mem_erasePieceIncidences.mp v.2.1).2
      (mem_erasePieceIncidences.mp w.1).2
  have m := d.2
  rw [rotate_key P Q T] at m
  exact (paid h.rot.rot d.1 m).elim (mem_erasePieceIncidences.mp u.2.1).2
    (mem_erasePieceIncidences.mp v.1).2

end OnlineReachabilityPreservers
