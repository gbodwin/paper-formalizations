import Spanning.LevelMaterial

namespace Spanning.Levels
open PairSet Memory.CPU
variable {n : ℕ} {I : Input n} {p : Schedule I} {q : Index n}

theorem Matches.side (h : Matches p q) (v w : Vertex n) :
    (testSide q (stop p v) v w).val = Levels.side p v w := by
  rw [← test_side]
  simp only [testSide,seq_val,get,h.history _ (stop_lt p v).le,
    (Regular.test_key ..).1,Prepare.same_bit h.witnesses]
  rfl

theorem Matches.query (h : Matches p q) (u v : Vertex n) :
    (runQuery q u v).val = answers p u v := by
  have a : read q.edges (key u v) = decide (key u v ∈ saved p) :=
    Bool.eq_iff_iff.mpr ((h.edges.exactBit _).trans (Iff.of_eq decide_eq_true_eq).symm)
  simp only [runQuery,seq_val,(Regular.test_key ..).1,load,lt,test,decide_eq_true_eq,h.limits]
  change (read q.edges (key u v) ||
    (if stop p (max u v) < stop p (min u v) then
      testSide q (stop p (max u v)) (max u v) (min u v) else
      testSide q (stop p (min u v)) (min u v) (max u v)).val) = _
  rw [a,answers,lookup]
  by_cases e : stop p (max u v) < stop p (min u v)
  · simp [key,e,not_le.mpr e,h.side]
  · simp [key,e,le_of_not_gt e,h.side]

def Serves (I : Input n) (q : Index n) (H : Graph (Vertex n)) :=
  Secure q.edges n ∧ Secure q.witnesses n ∧
    ∀ u v : Vertex n, q.limit u*n+v.val < n*n ∧ n*n ≤ cap n ∧
      (runQuery q u v).val = (runQuery q v u).val ∧
      ((matrixQuery q I u v).val = true ↔ key u v ∈ H) ∧
      (key u v ∈ I.graph → ((runQuery q u v).val = true ↔ key u v ∈ H)) ∧
      (runQuery q u v).steps = 10*height n+24 ∧
      (matrixQuery q I u v).steps = 10*height n+26

theorem Matches.serves (h : Matches p q) (le : p.rounds ≤ n) :
    Serves I q (I.graph.filter fun e => lookup p e) := by
  obtain ⟨_,all⟩ := lemma_six p
  refine ⟨h.edges.safe,h.witnesses.safe,fun u v => ?_⟩
  obtain ⟨a,b⟩ := slot_safe p le u v
  rw [h.limits]
  refine ⟨a,b,?_,?_,?_,query_cost ..,?_⟩
  · rw [h.query,h.query]
    exact (all u v).1
  · simp only [matrixQuery,seq_val,h.query]
    exact (all u v).2.1
  · rw [h.query]
    exact (all u v).2.2
  · simp only [matrixQuery,seq_steps,query_cost]

end Spanning.Levels
