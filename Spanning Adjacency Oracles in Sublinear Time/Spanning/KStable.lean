import Spanning.KReturns
import Spanning.KFixedUpper

namespace Spanning.CertRead
open Memory Memory.Bounds Sampling Sampling.Machine Finset
variable {n L R k d : ℕ} {I : Input n}

def always (I : Input n) (k : ℕ) (ds : List (RAM.Local n)) :=
  ds.length ≤ k ∧ (∀ x ∈ ds, RAM.Readable x) ∧
  (∃ H ⊆ I.graph, Adjacency.Answers (reader n) ds I H) ∧
  ∀ u v, ((reader n).promised ds u v).steps ≤ k*(10*Nat.clog 2 n+13)+1 ∧
    ∀ dec, ((reader n).ordinary ds dec u v).steps ≤ k*(10*Nat.clog 2 n+13)+3

theorem linked_always {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}
    (a : Linked n ds ss) (b : ds.length ≤ k) (I : Input n) : always I k ds := by
  refine ⟨b,a.readable,⟨_,filter_subset _ _,a.answers I⟩,fun u v => ⟨?_,fun dec => ?_⟩⟩
  · change (ask u v ds).steps ≤ _
    rw [ask_cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _
  · rw [read_limit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _

theorem returned_always (h : Limits n L R) (I : Input n) (o : Order n) (j k : ℕ)
    (z : BlockTape L d) :
    always I k (((construct I o L R j k 0 []).execute z).val.getD []) := by
  cases e : ((construct I o L R j k 0 []).execute z).val with
  | none => exact linked_always Linked.nil (Nat.zero_le _) I
  | some ds =>
    obtain ⟨len,vs,ok⟩ := execute_output (construct_outputs h Linked.nil I o j k 0) z e
    exact linked_always ok (by simpa using len.le) I

end Spanning.CertRead
