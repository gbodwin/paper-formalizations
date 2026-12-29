import Spanning.Certificate

/-! OR over the original input graph versus iterative removal. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {ss : List (State V)}

def answers (G : Graph V) (ss : List (State V)) : Graph V :=
  G.filter fun e => ss.any (fun s => s.query e)

@[simp] theorem mem_answers {e : V × V} :
    e ∈ answers G ss ↔ e ∈ G ∧ ∃ s ∈ ss, s.query e = true := by
  simp [answers]

inductive Runs : Graph V → List (State V) → Prop
| nil (G : Graph V) : Runs G []
| cons {G : Graph V} {s : State V} {ss : List (State V)} :
    State.Built G s → Runs (G \ State.output G s) ss → Runs G (s :: ss)

theorem or_step (G : Graph V) (s : State V) (ss : List (State V)) :
    answers G (s :: ss) = State.output G s ∪ answers (G \ State.output G s) ss := by
  ext e
  by_cases h : s.query e = true
  · simp [answers,State.output,h]
  · simp [answers,State.output,h]

theorem actual_stages (r : Runs G ss) : Stages G ss.length (answers G ss) := by
  induction r with
  | @nil G =>
    have empty : answers G [] = ∅ := by ext; simp
    rw [empty]
    exact .zero _
  | cons h _ ih =>
    rw [or_step,List.length_cons]
    exact .step h ih

theorem lemma_2_8_or (r : Runs G ss) : Certificate G (answers G ss) ss.length :=
  lemma_2_8 (actual_stages r)

end Spanning
