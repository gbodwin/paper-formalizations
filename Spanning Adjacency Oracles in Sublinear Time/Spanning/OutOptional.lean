import Spanning.OutAlways
import Spanning.TotalReader

namespace Spanning.Out
open Adjacency Finset
variable {n d : ℕ} {I : Input n}

/-- An abort returns the input graph, preserving spanning even if
random ranks cannot be generated from the bounded tape. -/
def optional (n : ℕ) : Reader n (Option (RAM.Local n)) :=
  withMatrix fun s u v =>
    match s with
    | none => ⟨true,2⟩
    | some x =>
      let q := (readSSS n).promised x u v
      ⟨q.val,1+q.steps⟩

theorem reader_cost : Polylog optional (fun _ _ => True) := by
  refine ⟨12,1,fun n s _ u v => ?_⟩
  have c := Memory.CPU.lookup_eq n
  unfold Memory.CPU.lookupCost height at c
  cases s <;> simp only [optional,withMatrix,readSSS,time,pow_one,height] <;>
    constructor <;> omega

def accepted (I : Input n) (s : Option (RAM.Local n)) :=
  I.graph.filter fun e => ((optional n).promised s e.1 e.2).val

theorem accepted_eq {a : RAM.Local n} {H : Graph (Vertex n)} (sub : H ⊆ I.graph)
    (h : Answers (readSSS n) a I H) : accepted I (some a) = H := by
  ext e
  rw [accepted,mem_filter]
  by_cases he : e ∈ I.graph
  · have eq := h.2 e.1 e.2 (by rwa [canonical I.simple he])
    rw [canonical I.simple he] at eq
    exact (and_iff_right he).trans eq
  · exact iff_of_false (fun u => he u.1) (fun u => he (sub u))

theorem every_oracle (hn : 2 ≤ n) (x : SeedFor I d) :
    let q := obtainOracle I d x
    let H := accepted I q.val
    q.steps ≤ allowance n d ∧ (∀ a, q.val = some a → RAM.Readable a) ∧
      Answers (optional n) q.val I H ∧ Spans I.graph H := by
  obtain ⟨steps,valid⟩ := all_outputs hn x
  refine ⟨steps,fun a e => (valid a e).1,?_⟩
  cases e : (obtainOracle I d x).val with
  | none =>
    have g : accepted I none = I.graph := by simp [accepted,optional,withMatrix]
    rw [g]
    refine ⟨⟨?_,?_⟩,Subset.rfl,fun _ _ => Iff.rfl⟩
    · intro u v
      simp [optional,withMatrix,Input.adj]
    · intro u v he
      exact iff_of_true rfl he
  | some a =>
    obtain ⟨H,ans,span⟩ := (valid a e).2
    rw [accepted_eq span.1 ans]
    exact ⟨ans,span⟩

end Spanning.Out
