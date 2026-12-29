import GateBound
import WTScore
namespace GraphRegularity.Gate
open Finset Machine Cost DPTime
variable {V : Type} [Fintype V] [DecidableEq V] {n a : ℕ}
variable (e : Fin n ≃ V) (B : V × V → ℚ) (ok : ℕ → Bool) (b : Bool)

def points (S : Finset V) := qScore B S b
def accepts (f : ℕ → Bool) (S : Finset V) := f S.card

theorem agrees (L : List (Finset V)) :
    winner (points B b) (accepts ok) ∅ L = (TableRun.scan B ok b L).1 := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    rw [winner,ih,TableRun.scan]
    simp only [select,points,accepts,TableRun.pick,keep]
    by_cases hx : ok x.card = true <;> by_cases hy : ok (TableRun.scan B ok b l).1.card = true <;>
      by_cases h : qScore B x b ≤ qScore B (TableRun.scan B ok b l).1 b <;> simp [hx,hy,h]

include e in
theorem fitsScore (h : ∀ p, Bits a (B p:ℝ)) (S : Finset V) :
    Fits (WT.fuel n a) (rep (points B b S)) := by
  obtain ⟨sm,op⟩ := WT.score_size e B b h (WT.encode e S)
  have le : Expr.width (WT.score e B b (WT.encode e S)).ops a ≤
      Expr.width (WT.kOps n + WT.sOps n) a := by
    unfold Expr.width
    gcongr
    omega
  unfold points
  rw [← WT.score_eq e B b S]
  exact fits_bits ((Expr.valBits sm).mono le)

/-- Finite-stack implementation of the optimizer's complete winner scan
on an encoded score table, with one flag per candidate and an empty seed. -/
theorem optimized (h : ∀ p, Bits a (B p:ℝ)) (L : List (Finset V)) :
    let M := L ++ [∅]
    let w := WT.fuel n a
    let d := table w (M.map (points B b))
    ∃ j, ∃ hj : j < M.length,
      WT.encode e M[j] = (WT.walk e B b a ok (L.map (WT.encode e))).1 ∧
      (Trace.advance tick)^[budget w L.length]
        (.load d (L.map (accepts ok)) [] 0 0 (ok 0)) =
        .out d j (ok M[j].card) := by
  intro M w d
  obtain ⟨j,hj,eq,t⟩ := scanTime (points B b) (accepts ok) ∅ w L (fitsScore e B b h)
  refine ⟨j,hj,?_,?_⟩
  · rw [(WT.walk_ok e B b h ok L).1,← agrees]
    exact congrArg (WT.encode e) eq
  · rw [← eq] at t
    exact t
end GraphRegularity.Gate
