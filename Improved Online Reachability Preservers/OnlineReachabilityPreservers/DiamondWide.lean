import OnlineReachabilityPreservers.DiamondPred

/-! Count terminal incidences with long robust incoming comparisons
and many rows with a usable suffix. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p S D L : ℕ} {rows : Fin p → List (Fin n)}

def wideRows (rows : Fin p → List (Fin n)) (L : ℕ) (y : Fin n) :=
  univ.filter fun i => y ∈ (rows i).take ((rows i).length-L)

theorem wide_next (ss : ∀ i, (rows i).Nodup) {y : Fin n}
    (rich : D < (wideRows rows L y).card) (i : Fin p) :
    ∃ g : Fin D ↪ Fin p, ∀ k, i ≠ g k ∧
      ∃ h : Fin L ↪ Fin n, ∀ l, Before rows (g k) y (h l) := by
  let A := (wideRows rows L y).erase i
  have size : D ≤ A.card := by
    have bound : (wideRows rows L y).card ≤ A.card + 1 :=
      (card_le_card (show wideRows rows L y ⊆ insert i A from fun j hj =>
        mem_insert.mpr (or_iff_not_imp_left.mpr fun h => mem_erase.mpr ⟨h,hj⟩))).trans
        (card_insert_le ..)
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥A) (by simpa using size)
  refine ⟨f.trans (Function.Embedding.subtype _),fun k => ?_⟩
  let j := (f k).val
  obtain ⟨diff,hj⟩ := mem_erase.mp (f k).property
  have on : y ∈ (rows j).take ((rows j).length-L) := (mem_filter.mp hj).2
  have mem : y ∈ rows j := List.mem_of_mem_take on
  have lt := (List.mem_take_iff_idxOf_lt mem).mp on
  obtain ⟨h,e⟩ := interval_embedding (S := L) (rows j) (ss j)
    (a := (rows j).idxOf y + 1) (by omega)
  exact ⟨Ne.symm diff,h,fun l => ⟨mem,(e l).1,show (rows j).idxOf y < (rows j).idxOf (h l) by
    rw [(e l).2]; omega⟩⟩

open scoped Classical in
noncomputable def farEnds (rows : Fin p → List (Fin n)) (S D L : ℕ) :=
  (univ : Finset (Fin p × Fin n)).filter fun t =>
    D < (wideRows rows L t.2).card ∧ ∃ x, StrongStep rows t.1 x t.2 ∧
      (rows t.1).idxOf x + S ≤ (rows t.1).idxOf t.2

theorem farEnds_count (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (S D L : ℕ) : (farEnds rows S D L).card * S * D * L ≤ n*n := by
  classical
  apply diamond_count free (fun {_ _ _ _} => unique)
  · intro t
    obtain ⟨x,h,far⟩ := (mem_filter.mp t.property).2.2
    exact h.starts (ss _) far
  intro t
  exact wide_next ss (mem_filter.mp t.property).2.1 _

end OnlineReachabilityPreservers.Detour
