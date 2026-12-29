import Spanning.TrieReady
import Spanning.StageLoop
import Spanning.RootRun

namespace Spanning.GeneralRead
open Memory.CPU
variable {n : ℕ}

theorem at_swap (m : Mode) (t : Layer n) (u v : Vertex n) (d : ℕ) :
    (atLayer m t u v d).val = (atLayer m t v u d).val := by
  simp only [atLayer,seq_val,min_comm u v,max_comm u v,Regular.check_swap m t.body u v]

theorem query_swap (m : Mode) (q : Code n) (u v : Vertex n) :
    (query m q u v).val = (query m q v u).val := by
  apply Bool.eq_iff_iff.mpr
  simp only [query,seq_val,load,lt,Bool.or_eq_true,some_layer,
    min_comm (q.degrees u) (q.degrees v)]
  exact or_congr Iff.rfl (exists_congr fun t => and_congr Iff.rfl
    (Iff.of_eq (congrArg (fun b => b = true) (at_swap m t u v _))))

theorem key_probe (m : Mode) (q : Option (Code n)) (u v : Vertex n) :
    (edgeOnly m q (key u v).1 (key u v).2).val = (edgeOnly m q u v).val := by
  rcases le_total u v with h|h
  · rw [key,min_eq_left h,max_eq_right h]
  rw [key,min_eq_right h,max_eq_left h]
  cases q with
  | none => rfl
  | some d => exact query_swap m d v u

theorem checks_any (m : Mode) (I : Input n) (q : Option (Code n))
    (h : ∀ c, q = some c → Ready c) :
    ∃ H ⊆ I.graph, Checks m I q H := by
  refine ⟨I.graph.filter (fun e => (edgeOnly m q e.1 e.2).val),Finset.filter_subset ..,
    verified m I q _ h ?_⟩
  intro u v
  change (I.adj u v && (edgeOnly m q u v).val) = true ↔ _
  rw [Finset.mem_filter,key_probe]
  simp [Input.adj]

end Spanning.GeneralRead
