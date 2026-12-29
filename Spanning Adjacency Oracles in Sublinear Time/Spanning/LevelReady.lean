import Spanning.LevelRead

namespace Spanning.Levels
open PairSet Memory.CPU
variable {n : ℕ} {I : Input n}

def matrixQuery (q : Index n) (I : Input n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  let b ← runQuery q u v
  (⟨I.adj u v && b,2⟩ : Memory.CPU.Task Bool)

theorem slot_safe (p : Schedule I) (bound : p.rounds ≤ n) (u v : Vertex n) :
    stop p u*n+v.val < n*n ∧ n*n ≤ cap n := by
  have t := stop_lt p u
  have b := Nat.mul_le_mul_right n (t.trans_le bound)
  rw [Nat.succ_mul] at b
  exact ⟨by have := v.isLt; omega,
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (capacity n).1⟩

theorem decode_levels (p : Schedule I) (bound : p.rounds ≤ n) :
    let q := index p
    let H := I.graph.filter fun e => lookup p e
    Spanner I.graph H (2*p.rounds-1) ∧ Secure q.edges n ∧ Secure q.witnesses n ∧
    ∀ u v, stop p u*n+v.val < n*n ∧ n*n ≤ cap n ∧
      (runQuery q u v).val = (runQuery q v u).val ∧
      ((matrixQuery q I u v).val = true ↔ key u v ∈ H) ∧
      (key u v ∈ I.graph → ((runQuery q u v).val = true ↔ key u v ∈ H)) ∧
      (runQuery q u v).steps = 10*height n+24 ∧
      (matrixQuery q I u v).steps = 10*height n+26 := by
  obtain ⟨s,h⟩ := lemma_six p
  obtain ⟨a,b⟩ := index_ready p
  refine ⟨s,a,b,fun u v => ?_⟩
  have z := slot_safe p bound u v
  refine ⟨z.1,z.2,?_,?_,?_,query_cost ..,?_⟩
  · rw [query_eq,query_eq]
    exact (h u v).1
  · simp only [matrixQuery,seq_val,query_eq]
    exact (h u v).2.1
  · rw [query_eq]
    exact (h u v).2.2
  · simp only [matrixQuery,seq_steps,query_cost]

end Spanning.Levels
