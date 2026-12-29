import PathDiscrepancy.TableWork

/-! Executable list of blocks in extraction order. A seed is queried
by block value or by column, with no conversion from a set to a list. -/
namespace PathDiscrepancy.Work
open Finset
variable {V : Type*} [DecidableEq V]

def emit (ps : List (List V)) (k : ℕ) : ℕ → Finset V → List (List V)
  | 0,_ => []
  | fuel+1,Y =>
    match (search Y k ps).1 with
    | none => []
    | some p =>
      let b := block Y k p
      b :: emit ps k fuel (Y \ b.toFinset)

theorem emit_eq (ps : List (List V)) (k fuel : ℕ) (Y : Finset V) :
    (emit ps k fuel Y).toFinset = (scan ps k fuel Y).1 ∧
    (emit ps k fuel Y).length ≤ fuel := by
  induction fuel generalizing Y with
  | zero => simp [emit,scan]
  | succ f ih =>
    rw [emit,scan]
    cases e : (search Y k ps).1 with
    | none => simp
    | some p =>
      obtain ⟨h,l⟩ := ih (Y \ (block Y k p).toFinset)
      simp only [List.toFinset_cons,h,List.length_cons]
      exact ⟨trivial,Nat.succ_le_succ l⟩

def orderedBlocks (ps : List (List V)) (Y : Finset V) (k : ℕ) :=
  emit ps k (Y.card+1) Y

theorem block_set (ps : List (List V)) (Y : Finset V) (k : ℕ) :
    (orderedBlocks ps Y k).toFinset = blocks ps Y k :=
  (emit_eq ps k _ Y).1

theorem block_size {ps : List (List V)} (hc : Undirected ps.toFinset)
    (Y : Finset V) {k : ℕ} (pos : 0 < k) :
    ∀ b ∈ orderedBlocks ps Y k, b.length ≤ Y.card := by
  intro b hb
  have mem : b ∈ blocks ps Y k := (block_set ps Y k) ▸ (List.mem_toFinset.mpr hb)
  have cov := (block_bound hc Y pos).1
  rw [← List.toFinset_card_of_nodup (cov.lengths hc.1 _ mem).1]
  exact card_le_card ((subset_biUnion_of_mem List.toFinset mem).trans cov.inside)

end PathDiscrepancy.Work
