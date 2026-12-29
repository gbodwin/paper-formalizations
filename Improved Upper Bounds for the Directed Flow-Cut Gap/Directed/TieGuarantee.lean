import Directed.TieRunner
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

open Online
open scoped Classical
variable {m C : ℕ}
theorem guarantee (h : Legal G s) (hn : 2 ≤ Fintype.card V)
    (hl : 1 ≤ L) (hu : (L:ℝ) ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (hc : 0 < C) :
    let n := Fintype.card V
    let r := online G s L C
    let d := Fair.height n (rounds n) C
    ∃ q, Schedule G L (logTwo n) (rounds n*C) q ∧
      Matches (code G s L C) (finish q) d ∧
      (finish q).prob (exceeds n m L) ≤ 1/(n:ℝ)^C ∧
      (∀ (A : Finset V → Prop) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ b ≥ N,
        seen r b A ≤ (finish q).prob A ∧ (finish q).prob A < seen r b A + ε) ∧
      (∀ t Y, result r t = some Y → Program.Transversal G (L:ℝ) Y) ∧
      (∀ b, seen r b (exceeds n m L) ≤ 1/(n:ℝ)^C) ∧
      (∀ b, Code.fair b (fun t => (used t (r t).2 : ℝ)) ≤ 2*(d:ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ b ≥ N, pending r b < ε) ∧
      ∀ t, (r t).1 ≤ rounds n*C*calls (initial G L).card := by
  intro n r d
  obtain ⟨q,u,e⟩ := batch_spec G s [] h (show 0 < Fintype.card V by omega)
    (zero_lt_one.trans_le hl) (rounds n*C)
  have f : Matches (code G s L C) (finish q) d := e.map answer
  have bnd := online_spec G s L C
  obtain ⟨correct,fail⟩ := selected hn hl hu he hc u
  refine ⟨q,u,f,fail,?_,?_,?_,?_,?_,bnd.bound⟩
  · intro A ε pos
    obtain ⟨N,z⟩ := f.exact.2 A ε pos
    exact ⟨N,fun b hb => by rw [(bnd.law b A).1]; exact z b hb⟩
  · intro t Y hit
    apply f.sound (Program.Transversal G (L:ℝ)) correct t Y
    have a := (pull_read t (code G s L C)).1
    rw [← bnd.same] at a
    have y := a.symm.trans hit
    cases z : Code.read t (code G s L C) with
    | emit x => rw [z] at y; exact congrArg Code.emit (Option.some.inj y)
    | fork => rw [z] at y; contradiction
  · intro b
    rw [(bnd.law b _).1]
    apply (Code.bracket f.ok b (f:=fun Y => if exceeds n m L Y then 1 else 0)
      (fun _ => by split <;> norm_num)).1.trans
    rw [f.same]
    exact fail
  · intro b
    have t (x : Tape) : used x (r x).2 = Code.spent x (code G s L C) := by
      rw [bnd.same]
      exact (pull_read x _).2.1
    simp only [t]
    exact f.work.1 b
  intro ε pos
  obtain ⟨N,z⟩ := f.work.2.2 ε pos
  exact ⟨N,fun b hb => by rw [(bnd.law b (fun _ => True)).2]; exact z b hb⟩
end Directed.Ties
