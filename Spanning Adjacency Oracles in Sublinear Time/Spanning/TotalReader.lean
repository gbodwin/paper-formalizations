import Spanning.TinyOracle

/-! A total decoder even on a clock or fair-bit timeout. The failure
branch stores an empty answer. Either branch still describes a fixed
undirected subgraph of the input. -/
namespace Spanning.Total
open Memory Adjacency
variable {n : ℕ}

abbrev Store (n : ℕ) := Option (Random.Result n)

def valid (s : Store n) := ∀ x, s = some x → RAM.Readable x.code

def reader (n : ℕ) : Reader n (Store n) :=
  withMatrix fun s u v =>
    match s with
    | none => ⟨false,2⟩
    | some x =>
      let q := (readSSS n).promised x.code u v
      ⟨q.val,1+q.steps⟩

theorem fast : Polylog reader (fun _ _ => True) := by
  refine ⟨12,1,fun n s _ u v => ?_⟩
  have c := CPU.lookup_eq n
  unfold CPU.lookupCost height at c
  cases s <;> simp only [reader,withMatrix,readSSS,time,pow_one,height] <;>
    constructor <;> omega

def graph (I : Input n) (s : Store n) :=
  I.graph.filter fun e => ((reader n).promised s e.1 e.2).val

theorem normalized (s : Store n) (u v : Vertex n) :
    ((reader n).promised s (key u v).1 (key u v).2).val =
      ((reader n).promised s u v).val := by
  have eq : key (key u v).1 (key u v).2 = key u v := by
    simp [key]
  cases s with
  | none => rfl
  | some x =>
    change RAM.answer x.code _ _ = RAM.answer x.code u v
    rw [RAM.answer_eq,RAM.answer_eq]
    simp only [RAM.Local.promised,eq]

theorem consistent (I : Input n) (s : Store n) :
    graph I s ⊆ I.graph ∧ Answers (reader n) s I (graph I s) := by
  refine ⟨Finset.filter_subset _ _,?_,?_⟩
  · intro u v
    rw [graph,Finset.mem_filter,normalized]
    change (I.adj u v && ((reader n).promised s u v).val) = true ↔ _
    rw [Bool.and_eq_true,Input.adj,decide_eq_true_eq]
  · intro u v g
    rw [graph,Finset.mem_filter,normalized,and_iff_right g]

theorem same_graph (I : Input n) (x : Random.Result n) {H : Graph (Vertex n)}
    (sub : H ⊆ I.graph) (a : Answers (readSSS n) x.code I H) : graph I (some x) = H := by
  ext e
  by_cases g : e ∈ I.graph
  · have z := ((consistent I (some x)).2.1 e.1 e.2).symm.trans (a.1 e.1 e.2)
    rwa [canonical I.simple g] at z
  exact iff_of_false (fun m => g ((consistent I _).1 m)) (fun m => g (sub m))

end Spanning.Total
