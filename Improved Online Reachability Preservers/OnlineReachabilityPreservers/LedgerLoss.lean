import OnlineReachabilityPreservers.LedgerCount
import OnlineReachabilityPreservers.MixedBlockPacking

/-! A small exceptional set pays for short tails, low degrees and
all remaining terminals reached by long returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset MixedBlock Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

open scoped Classical in
noncomputable def far (rows : Fin p → List (Fin n)) (h D L : ℕ) :=
  (univ : Finset (Fin p × Fin n)).filter fun t =>
    Long rows h L t.1 t.2 ∧ D+h+4 < (wideRows rows L t.2).card

theorem far_count {h D : ℕ} (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (rich : Rich rows (D+h+4)) (L : ℕ) :
    (far rows h D L).card * L * D * L * D ≤ 2^(h+3)*(n*p) := by
  classical
  exact Ledger.count ss free rich _ (fun t => (mem_filter.mp t.property).2.1)
    (fun t => (mem_filter.mp t.property).2.2)

theorem loss (rows : Fin p → List (Fin n)) (h D L : ℕ) :
    ∃ E : Finset (Fin p × Fin n), E.card ≤ p*L + n*(D+h+4) + (far rows h D L).card ∧
      ∀ i x y a, (i,y) ∉ E → Before rows i x y → Route rows y x a → a.Nodup →
        i ∉ a → a.length ≤ h → (rows i).idxOf y < (rows i).idxOf x + L := by
  classical
  let tail (i) := ((rows i).drop ((rows i).length-L)).toFinset
  let low (y : Fin n) := if (wideRows rows L y).card ≤ D+h+4 then
    (wideRows rows L y).image (fun i => (i,y)) else ∅
  have cost : (cells tail).card ≤ p*L := by
    rw [cell_count]
    apply (sum_le_sum (g := fun _ => L) ?_).trans (by simp)
    intro i _
    apply (List.toFinset_card_le _).trans
    rw [List.length_drop]
    omega
  have pay : (univ.biUnion low).card ≤ n*(D+h+4) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D+h+4) ?_).trans (by simp)
    intro y _
    unfold low
    split
    · exact card_image_le.trans (by assumption)
    simp
  refine ⟨cells tail ∪ univ.biUnion low ∪ far rows h D L,
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add cost pay)) le_rfl),?_⟩
  intro i x y a off step back nd out len
  simp only [mem_union,not_or] at off
  have rich : D+h+4 < (wideRows rows L y).card := by
    by_contra! small
    have on := step.2.1
    rw [← List.take_append_drop ((rows i).length-L) (rows i),List.mem_append] at on
    rcases on with pre|post
    · apply off.1.2
      refine mem_biUnion.mpr ⟨y,mem_univ _,?_⟩
      unfold low
      simp only [small, ↓reduceIte]
      exact mem_image_of_mem _ (show i ∈ wideRows rows L y from mem_filter.mpr ⟨mem_univ _,pre⟩)
    exact off.1.1 (cell_mem.mpr (List.mem_toFinset.mpr post))
  exact lt_of_not_ge fun gap => off.2 (mem_filter.mpr ⟨mem_univ _,⟨x,a,step,gap,back,nd,out,len⟩,rich⟩)

end OnlineReachabilityPreservers.Detour.Ledger
