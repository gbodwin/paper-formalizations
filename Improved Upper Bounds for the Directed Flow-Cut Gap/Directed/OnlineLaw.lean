import Directed.OnlineProgram
namespace Directed.Online
open Maker Adaptive Fair Finset
open scoped Classical
variable {X V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {L : ℚ} {C m : ℕ}

def result (u : Runner X) (t : Tape) := (u t).2.map Prod.fst

noncomputable def seen (u : Runner X) (b : ℕ) (A : X → Prop) : ℝ :=
  Code.fair b fun t => match result u t with
    | none => 0
    | some x => if A x then 1 else 0

noncomputable def pending (u : Runner X) (b : ℕ) : ℝ :=
  Code.fair b fun t => match result u t with
    | none => 1
    | some _ => 0

theorem Models.law {u : Runner X} {c : Code X} {k : ℕ} (h : Models u c k)
    (b : ℕ) (A : X → Prop) :
    seen u b A = c.seen b (fun x => if A x then 1 else 0) ∧ pending u b = c.tail b := by
  constructor <;> apply congrArg (Code.fair b) <;> funext t <;>
    simp only [result,h.same,(pull_read t c).1] <;> cases Code.read t c <;> rfl

theorem valid (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : (L:ℝ) ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (hc : 0 < C) :
    let n := Fintype.card V
    let r := run G L C
    let d := Fair.height n (rounds n) C
    ∃ p, Original G (L:ℝ) (logTwo n) p ∧
      Printed G (logTwo n) (P0 G (L:ℝ)) univ (w0 (L:ℝ)) (1/(L:ℝ)) p ∧
      (let q := p.runs (rounds n*C)
       let law := q.bind fun i => .pure (answer (q.out i))
       law.prob (exceeds n m L) ≤ 1/(n:ℝ)^C ∧
       ∀ (A : Finset V → Prop) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ b ≥ N,
         seen r b A ≤ law.prob A ∧ law.prob A < seen r b A + ε) ∧
      (∀ t Y, result r t = some Y → Program.Transversal G (L:ℝ) Y) ∧
      (∀ b, seen r b (exceeds n m L) ≤ 1/(n:ℝ)^C) ∧
      (∀ b, Code.fair b (fun t => (used t (r t).2 : ℝ)) ≤ 2*(d:ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ b ≥ N, pending r b < ε) := by
  intro n r d
  obtain ⟨p,a,k,eq,ok,w,_,_,hit,fail⟩ := algorithm_spec G hn hl hu he hc
  have e := run_spec G L C
  refine ⟨p,a,k,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact (eq.1 _).symm.trans_le fail
  · intro A ε pos
    obtain ⟨N,h⟩ := eq.2 A ε pos
    exact ⟨N,fun b hb => by rw [(e.law b A).1]; exact h b hb⟩
  · intro t Y h
    apply hit t Y
    have y := ((finite G L C t).2.1).symm.trans h
    cases z : (metered t (algorithm G L C)).2 with
    | emit x => rw [z] at y; exact congrArg Code.emit (Option.some.inj y)
    | fork => rw [z] at y; contradiction
  · intro b
    rw [(e.law b _).1]
    exact (Code.bracket ok b (f:=fun Y => if exceeds n m L Y then 1 else 0)
      (fun _ => by split <;> norm_num)).1.trans fail
  · intro b
    have t : ∀ s, used s (r s).2 = Code.spent s (algorithm G L C) := fun s => (finite G L C s).2.2
    simp only [t]
    exact w.1 b
  intro ε pos
  obtain ⟨N,h⟩ := w.2.2 ε pos
  exact ⟨N,fun b hb => by rw [(e.law b (fun _ => True)).2]; exact h b hb⟩
end Directed.Online
