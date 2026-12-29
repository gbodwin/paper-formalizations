import ScalarEngine
namespace GraphRegularity.Gate.Program
open Machine Cost
theorem perOp_eq (w : ℕ) :
    perOp w = 108*w^3+300*w^2+323*w+131 := by
  unfold perOp Scalar.time Raw.cap Pad.time Trim.time Reduce.time Reduce.last
    Euclid.pass Nonzero.time Copy.time Divider.budget
  ring

theorem length (w : ℕ) (e : Expr) :
    (code w e).length = (e.ops+1)*(w+1)+e.ops := by
  induction e with
  | lit x => simp [code,push,Expr.ops,record]
  | binary op a b ia ib =>
    rw [code,List.length_append,List.length_append,ia,ib,Expr.ops,List.length_singleton]
    ring

theorem machine {k b : ℕ} {e : Expr} (h : Expr.Small b e) (hk : e.ops ≤ k) :
    let w := Expr.width k b + 1
    (Trace.advance step)^[bill w k+1] (.next (code w e) []) = .done (record w e.value) := by
  intro w
  have t := execute h hk [] []
  dsimp only at t
  rw [List.append_nil,List.append_nil] at t
  have z : bill w e.ops ≤ bill w k := by unfold bill; gcongr
  exact ((t.mono z).trans (.one rfl)).run rfl

variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n} {x y : VecQ n}
theorem pivot (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ))
    (hx : ∀ i, Bits b (x i:ℝ)) (hy : ∀ i, Bits b (y i:ℝ)) (z : Bool) (i : Bool × Fin n) :
    let w := precision n b
    (Trace.advance step)^[bill w (adjOps n)+1] (.next (code w (adjust M u x y z i)) []) =
      .done (record w (project M u x y z i)) := by
  obtain ⟨a,c⟩ := adjustment M u x y hm hu hx hy z i
  exact machine a c

open Occ.Word
theorem residual (P : Occ.Part (Fin n)) (ha : WL.Sized b M) (hd : WL.Sized b u)
    (p : Fin n × Fin n) :
    let w := Expr.width (residualOps n) b + 1
    (Trace.advance step)^[bill w (residualOps n)+1]
      (.next (code w (residualE P M u p)) []) =
      .done (record w (RefineRun.entry M u P.f p).1) := by
  obtain ⟨a,c⟩ := residual_valid P ha hd p
  rw [← residual_eq]
  exact machine a c
end GraphRegularity.Gate.Program
