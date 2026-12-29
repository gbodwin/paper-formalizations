import Spanning.KResidualRuns

namespace Spanning.CertRead
open Memory Bounds Sampling Sampling.Machine Finset
variable {n L R k d : ℕ} {I : Input n} {ds : List (RAM.Local n)}

theorem completed_certificate (h : Limits n L R) (I : Input n) (o : Order n) (j k : ℕ)
    (z : BlockTape L d) (e : ((construct I o L R j k 0 []).execute z).val = some ds) :
    Certificate I.graph (response I ds) k := by
  obtain ⟨vs,link,runs,len⟩ := execute_output (residual_stages h Linked.nil I o j k 0) z e
  have eq : remaining I.graph [] = I.graph := by ext; simp [remaining]
  rw [eq] at runs
  have cert := lemma_2_8_or runs
  rw [len] at cert
  have rev : answers I.graph (vs.reverse ++ []) = answers I.graph vs := by ext; simp
  have a := link.answers I
  rw [rev] at a
  rwa [response_eq cert.1 a]

def robust (I : Input n) (ds : List (RAM.Local n)) : Graph (Vertex n) :=
  if ds.isEmpty then I.graph else response I ds

theorem robust_certificate (h : Limits n L R) (I : Input n) (hn : 2 ≤ n) (k : ℕ)
    (z : BlockTape L d) :
    Certificate I.graph (robust I (prepare I hn R k z).val) k := by
  unfold robust
  split
  · exact ⟨Subset.rfl,fun _ _ _ => ⟨Subset.rfl,fun _ _ => Iff.rfl⟩⟩
  · rename_i a
    simp only [prepare] at a ⊢
    cases e : ((construct I (Random.Port.canonical hn) L R (L*99) k 0 []).execute z).val with
    | none => simp [e] at a
    | some us => exact completed_certificate h I _ _ k z e

end Spanning.CertRead
