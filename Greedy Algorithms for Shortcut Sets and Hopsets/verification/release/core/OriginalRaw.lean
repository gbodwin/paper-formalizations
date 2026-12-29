import OriginalAlgorithm
import GreedyShortcuts.ChainCoverCycleDriver

namespace GreedyShortcuts.ChainCoverFlow.SparseInput
open DirectedPaths CanonicalSegments Finset

theorem DecodedCover.original_card_active {out : DecodedCover} {records : List (ℕ × ℕ)}
    {total ell : ℕ} (h : out.Realizes records total ell)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (D : ℕ) (hD : 2 ≤ D)
    (hN : total ≤ (D+1)^3) :
    (DecodedCover.originalShortcuts h hG D).card ≤
      (6*PathFour.computedHeight total+1)*total + 2*(2^126*(total*ell)/D^2+1) := by
  let T := DecodedCover.context h hG
  let edge := rawEdge records total
  have he : ∀ u v, edge u v = true ↔ T.G u v := rawEdge_iff records total
  have hbase : T.base.card ≤ (6*PathFour.computedHeight total+1)*total := by
    change T.base.card ≤ T.K*total
    simpa only [ChainDistance.Context.base,Fintype.card_fin] using
      (ChainNormalization.union_card_le T.chains T.disjoint T.witnesses)
  have hg : (ChainExecutableGreedy.output T edge D).card ≤
      2*(2^126*T.important.card/D^2+1) := by
    unfold ChainExecutableGreedy.output
    exact (ChainExecutableGreedy.represents T edge he D hD).final_card_of_cubic_budget
      _ D _ (by omega) (by decide)
      (T.step_cubic_bounds_of_candidate D hD _ (T.active_candidate D hD (by simpa using hN)))
  have hcount : T.important.card ≤ total*ell :=
    (show T.important.card ≤ total*out.slots from by simpa using T.important_card).trans
      (Nat.mul_le_mul_left total h.1)
  apply (Finset.card_union_le T.base (ChainExecutableGreedy.output T edge D)).trans
  exact Nat.add_le_add hbase (hg.trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ hcount)) _)))

/-- Raw records, checked cover, four-hop preprocessing and the unchanged
original executable. The size denominator is the actual cutoff squared. -/
theorem cycleOriginalRun_active (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records)))
    (hD : 2 ≤ D) (hN : total ≤ (D+1)^3) :
    let G := edgeGraph (originalEdges total records)
    ∃ H, cycleOriginalRun records total ell D bound he hle hG = some H ∧
      H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight total+1)*total + 2*(2^126*(total*ell)/D^2+1) ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 2*(total/ell)+5*D+4 := by
  obtain ⟨out,ho⟩ := Option.isSome_iff_exists.mp (cycleCover_complete records total ell bound he hle hG)
  obtain ⟨hlegal,hr,hh⟩ := DecodedCover.originalShortcuts_spec out.property hG D hD
  exact ⟨_,by simp only [cycleOriginalRun,ho,Option.map_some],hlegal,
    DecodedCover.original_card_active out.property hG D hD hN,hr,hh⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
