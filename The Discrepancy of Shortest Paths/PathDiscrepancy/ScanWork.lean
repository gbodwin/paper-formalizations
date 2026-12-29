import PathDiscrepancy.Trials

/-! Count vertex membership probes in full filtering passes through
the rows, including construction of the successful block. -/
namespace PathDiscrepancy.Work
open Finset
variable {V : Type*} [DecidableEq V] {ps : List (List V)} {U : Finset V}

def probes (Y : Finset V) (k : ℕ) : List (List V) → ℕ
  | [] => 0
  | p::t => p.length + if k ≤ (retain Y p).length then 0 else probes Y k t

def filtering (ps : List (List V)) (k : ℕ) : ℕ → Finset V → ℕ
  | 0,_ => 0
  | fuel+1,Y =>
    probes Y k ps + match (search Y k ps).1 with
      | none => 0
      | some p => p.length + filtering ps k fuel (Y \ (block Y k p).toFinset)

theorem probes_le (Y : Finset V) (k n : ℕ) (h : ∀ p ∈ ps, p.length ≤ n) :
    probes Y k ps ≤ (search Y k ps).2 * n := by
  induction ps with
  | nil => simp [probes,search]
  | cons p t ih =>
    have l := h p (by simp)
    have r := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [probes,search]
    split
    · simpa using l
    · dsimp only
      rw [Nat.succ_mul]
      omega

theorem filtering_le (Y : Finset V) (k fuel n : ℕ) (h : ∀ p ∈ ps, p.length ≤ n) :
    filtering ps k fuel Y ≤ fuel * ((ps.length + 1) * n) := by
  induction fuel generalizing Y with
  | zero => simp [filtering]
  | succ f ih =>
    have a := (probes_le Y k n h).trans (Nat.mul_le_mul_right n (search_spec Y k ps).1)
    rw [filtering,Nat.succ_mul,Nat.succ_mul]
    cases e : (search Y k ps).1 with
    | none => dsimp only; omega
    | some p =>
      have b := h p ((search_spec Y k ps).2.1 _ e).1
      have c := ih (Y \ (block Y k p).toFinset)
      rw [Nat.succ_mul] at c
      change probes Y k ps + (p.length + filtering ps k f (Y \ (block Y k p).toFinset)) ≤ _
      exact (Nat.add_le_add a (Nat.add_le_add b c)).trans_eq (by ring)

theorem scan_probes (h : Contiguous ps.toFinset)
    (sub : ∀ p ∈ ps.toFinset, p.toFinset ⊆ U) {Y : Finset V} (small : Y ⊆ U) (k : ℕ) :
    filtering ps k (Y.card+1) Y ≤ (U.card+1) * ((ps.length+1) * U.card) := by
  refine (filtering_le Y k _ U.card ?_).trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (card_le_card small)))
  intro p hp
  have m := List.mem_toFinset.mpr hp
  rw [← List.toFinset_card_of_nodup (h.simple _ m)]
  exact card_le_card (sub p m)

end PathDiscrepancy.Work
