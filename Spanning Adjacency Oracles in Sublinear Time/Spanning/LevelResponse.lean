import Spanning.LevelAlways

namespace Spanning.Levels
open Memory.CPU Finset
variable {n k j : ℕ} {I : Input n}

def edgeResponse (q : Option (Index n)) (u v : Vertex n) : Memory.CPU.Task Bool := do
  jump
  match q with
  | none => pure true
  | some c => runQuery c u v

def fullResponse (q : Option (Index n)) (I : Input n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  let b ← edgeResponse q u v
  (⟨I.adj u v && b,2⟩ : Memory.CPU.Task Bool)

def Answers (I : Input n) (q : Option (Index n)) (H : Graph (Vertex n)) :=
  (∀ c, q = some c → Serves I c H) ∧ ∀ u v : Vertex n,
    ((fullResponse q I u v).val = true ↔ key u v ∈ H) ∧
    (key u v ∈ I.graph → ((edgeResponse q u v).val = true ↔ key u v ∈ H)) ∧
    (edgeResponse q u v).steps ≤ 10*height n+25 ∧
    (fullResponse q I u v).steps ≤ 10*height n+27

theorem Serves.answers {c : Index n} {H : Graph (Vertex n)} (h : Serves I c H) :
    Answers I (some c) H := by
  refine ⟨fun y e => by cases e; exact h,fun u v => ?_⟩
  obtain ⟨_,_,_,a,b,t,_⟩ := h.2.2 u v
  refine ⟨a,b,?_,?_⟩ <;>
    simp only [fullResponse,edgeResponse,seq_steps,jump,t] <;> omega

theorem every_result (A B : ℕ) (z : Toss I k j (counts I j A B)) (u : Requests n) (le : k+1 ≤ n) :
    ∃ H ⊆ I.graph, Answers I (numerical I k j A B z u).val H ∧
      Spanner I.graph H (2*(k+1)-1) := by
  cases e : (numerical I k j A B z u).val with
  | none =>
    refine ⟨I.graph,Subset.rfl,⟨by simp,?_⟩,
      spanner_of_edges Subset.rfl (fun _ g => (Short.edge g).relax (by omega))⟩
    intro v w
    simp [fullResponse,edgeResponse,jump,Input.adj]
  | some c =>
    obtain ⟨H,s,h,t⟩ := numerical_safe A B z u le e
    exact ⟨H,s,h.answers,t⟩

end Spanning.Levels
