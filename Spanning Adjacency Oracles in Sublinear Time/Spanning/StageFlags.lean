import Spanning.StageBase

namespace Spanning.Stage.Start
open Memory.CPU Multi Color Finset
variable {n : ℕ}

def band (d : Vertex n → ℕ) (lo hi : ℕ) : List (Vertex n) → Memory.CPU.Task Bool
| [] => ⟨false,1⟩
| v::xs => do
  let old ← band d lo hi xs
  let t ← load d v
  let low ← lt t lo
  let high ← lt t hi
  let ok ← (⟨(!low) && high,2⟩ : Memory.CPU.Task Bool)
  let hit ← (⟨ok || old,1⟩ : Memory.CPU.Task Bool)
  iterate
  pure hit

theorem band_spec (d : Vertex n → ℕ) (lo hi : ℕ) (xs : List (Vertex n)) :
    (band d lo hi xs).steps = 9*xs.length+1 ∧
    ((band d lo hi xs).val = true ↔ ∃ v ∈ xs, lo ≤ d v ∧ d v < hi) := by
  induction xs with
  | nil => simp [band]
  | cons v xs ih =>
    simp only [band,seq_val,seq_steps,ret_val,ret_steps,load,lt,iterate,List.length_cons,ih.1]
    refine ⟨by omega,?_⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      not_lt,decide_eq_true_eq,ih.2,List.mem_cons]
    constructor
    · rintro (p|⟨w,u,h⟩)
      · exact ⟨v,.inl rfl,p⟩
      · exact ⟨w,.inr u,h⟩
    · rintro ⟨w,rfl|u,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w,u,h⟩

def flags (d : Vertex n → ℕ) (b : ℕ) (old : ℕ → Bool) :
    ℕ → Memory.CPU.Task (ℕ × (ℕ → Bool))
| 0 => ⟨(b,old),1⟩
| k+1 => do
  let a ← flags d b old k
  let hi ← add a.1 a.1
  let hit ← band d a.1 hi (List.finRange n)
  let row ← store a.2 k hit
  iterate
  pure (hi,row)

theorem flags_spec (d : Vertex n → ℕ) (b k : ℕ) (old : ℕ → Bool) :
    let q := flags d b old k
    q.steps = k*(9*n+6)+1 ∧ q.val.1 = 2^k*b ∧
      ∀ i < k, q.val.2 i = true ↔ ∃ v, 2^i*b ≤ d v ∧ d v < 2*(2^i*b) := by
  induction k with
  | zero => simp [flags]
  | succ k ih =>
    obtain ⟨cost,e,prev⟩ := ih
    dsimp only
    simp only [flags,seq_val,seq_steps,ret_val,ret_steps,add,store,iterate,cost,e,
      (band_spec ..).1,List.length_finRange,Nat.succ_mul k]
    refine ⟨by omega,by ring,fun i hi => ?_⟩
    by_cases h : i = k
    · subst i
      rw [Function.update_self,(band_spec ..).2]
      simp only [List.mem_finRange,true_and,two_mul]
    · rw [Function.update_of_ne h]
      exact prev i (by omega)

end Spanning.Stage.Start
