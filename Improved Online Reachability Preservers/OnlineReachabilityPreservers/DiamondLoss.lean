import OnlineReachabilityPreservers.DiamondWide
import OnlineReachabilityPreservers.MixedBlockPacking

/-! A small exceptional set pays for short tails, low degrees and
all remaining terminals reached by long robust comparisons. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset MixedBlock
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem diamond_loss (rows : Fin p → List (Fin n)) (S D L : ℕ) :
    ∃ E : Finset (Fin p × Fin n), E.card ≤ p*L + n*D + (farEnds rows S D L).card ∧
      ∀ i x y, (i,y) ∉ E → StrongStep rows i x y →
        (rows i).idxOf y < (rows i).idxOf x + S := by
  classical
  let tail (i) := ((rows i).drop ((rows i).length-L)).toFinset
  let low (y : Fin n) := if (wideRows rows L y).card ≤ D then
    (wideRows rows L y).image (fun i => (i,y)) else ∅
  have cost : (cells tail).card ≤ p*L := by
    rw [cell_count]
    apply (sum_le_sum (g := fun _ => L) ?_).trans (by simp)
    intro i _
    apply (List.toFinset_card_le _).trans
    rw [List.length_drop]
    omega
  have pay : (univ.biUnion low).card ≤ n*D := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D) ?_).trans (by simp)
    intro y _
    unfold low
    split
    · exact card_image_le.trans (by assumption)
    simp
  refine ⟨cells tail ∪ univ.biUnion low ∪ farEnds rows S D L,
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add cost pay)) le_rfl),?_⟩
  intro i x y off step
  simp only [mem_union,not_or] at off
  have rich : D < (wideRows rows L y).card := by
    by_contra! small
    have on := step.1.2.1
    rw [← List.take_append_drop ((rows i).length-L) (rows i),List.mem_append] at on
    rcases on with pre|post
    · apply off.1.2
      refine mem_biUnion.mpr ⟨y,mem_univ _,?_⟩
      unfold low
      simp only [small, ↓reduceIte]
      exact mem_image_of_mem _ (show i ∈ wideRows rows L y from mem_filter.mpr ⟨mem_univ _,pre⟩)
    exact off.1.1 (cell_mem.mpr (List.mem_toFinset.mpr post))
  exact lt_of_not_ge fun far => off.2 (mem_filter.mpr ⟨mem_univ _,rich,x,step,far⟩)

end OnlineReachabilityPreservers.Detour
