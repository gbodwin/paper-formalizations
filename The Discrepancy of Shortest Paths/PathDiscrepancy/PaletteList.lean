import PathDiscrepancy.BlockList

/-! One visit per block. Test ownership in the original list and
advance the phase only in the retained list. The count allows complete
membership and phase passes, and a separate pass to filter each list. -/
namespace PathDiscrepancy.Work
open Finset
variable {V X : Type*} [DecidableEq X]

def visit (cols : List V → List X) (phase : List V → List X)
    (coin : List V ⊕ X → Bool) (x : X) : List (List V) → Bool × Bool × ℕ
  | [] => (false,false,0)
  | b::bs =>
    let (seen,ok,c) := visit cols phase coin x bs
    let hit := decide (x ∈ cols b)
    (hit || seen,(hit && applyPhase (coin (.inl b)) (phaseAt x (phase b))) || ok,
      1 + 2*(cols b).length + (phase b).length + c)

def readBit (B : List (List V)) (cols phase : List V → List X)
    (coin : List V ⊕ X → Bool) (x : X) :=
  let (seen,ok,c) := visit cols phase coin x B
  (if seen then ok else coin (.inr x),c+1)

theorem visit_spec (B : List (List V)) (cols phase : List V → List X)
    (coin : List V ⊕ X → Bool) (x : X) :
    ((visit cols phase coin x B).1 ↔ ∃ b ∈ B, x ∈ cols b) ∧
    ((visit cols phase coin x B).2.1 ↔ ∃ b ∈ B, x ∈ cols b ∧
      applyPhase (coin (.inl b)) (phaseAt x (phase b)) = true) := by
  induction B with
  | nil => simp [visit]
  | cons b bs ih =>
    simp only [visit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih.1,ih.2]
    simp

variable [DecidableEq V]
theorem read_eq (B : List (List V)) (cols phase : List V → List X)
    (coin : List V ⊕ X → Bool) (x : X) :
    (readBit B cols phase coin x).1 =
    palette B.toFinset (fun b => (cols b).toFinset)
      (fun b y => phaseAt y (phase b)) coin x := by
  obtain ⟨h,k⟩ := visit_spec B cols phase coin x
  apply Bool.eq_iff_iff.mpr
  simp only [readBit,palette,mem_biUnion,List.mem_toFinset,h]
  split <;> simp_all

omit [DecidableEq V] in
theorem visit_bound (B : List (List V)) (cols phase : List V → List X)
    (coin : List V ⊕ X → Bool) (x : X) {n : ℕ}
    (size : ∀ b ∈ B, (cols b).length ≤ n ∧ (phase b).length ≤ n) :
    (visit cols phase coin x B).2.2 ≤ B.length * (1+3*n) := by
  induction B with
  | nil => simp [visit]
  | cons b bs ih =>
    have cap := size b (by simp)
    have tail := ih fun _ h => size _ (List.mem_cons_of_mem _ h)
    rw [visit,List.length_cons,Nat.succ_mul bs.length,Nat.add_comm (bs.length * _)]
    exact Nat.add_le_add (by omega) tail

end PathDiscrepancy.Work
