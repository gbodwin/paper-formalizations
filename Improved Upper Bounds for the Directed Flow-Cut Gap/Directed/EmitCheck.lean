import Directed.EmitLookup
namespace Directed.Emit
open Poly Maker Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) {n e : ℕ} (ix : V ≃ Fin n) (B : ℚ) (p : Packet V n e)

def column (j : V) := contract G U a b ix (fun i => if j=i then 1 else 0)
  (fun S => if j ∈ S then -1 else 0) p.2
def bill := contract G U a b ix (fun _ => 4*B) (fun _ => -1) p.2

def graphCheck : Bool :=
  primal G U a b (readX p) B &&
    decide ((∀ j, -1 ≤ column G U a b ix p j) ∧
      dot (fun _ => -1) (readX p) = bill G U a b ix B p)

theorem graph_equiv :
    let R := rowSet G U a b
    graphCheck G U a b ix B p =
      Poly.check (matrix R) (rhs R B) (fun _ => -1) (labels ix R) p := by
  intro R
  have c (j : V) : column G U a b ix p j =
      ∑ i, matrix R i j * readY (labels ix R) p.2 i := by
    rw [column,contract_eq]
    apply sum_congr rfl
    rintro (i|S) _ <;> rfl
  have r : bill G U a b ix B p = dot (rhs R B) (readY (labels ix R) p.2) :=
    contract_eq ..
  have nn : ∀ i, 0 ≤ readY (labels ix R) p.2 i := dual_nn _ _
  apply Bool.eq_iff_iff.mpr
  simp only [graphCheck,Bool.and_eq_true,primal_iff,decide_eq_true_eq,Poly.check,
    LP.Dual,c,r,nn,implies_true,true_and]
  rfl

theorem graph_sound (h : graphCheck G U a b ix B p = true) :
    let R := rowSet G U a b
    let D := fun _ : V => (-1:ℚ)
    LP.Primal (matrix R) (rhs R B) (readX p) ∧
      LP.Dual (matrix R) D (readY (labels ix R) p.2) ∧
      (∀ u, LP.Primal (matrix R) (rhs R B) u → dot D u ≤ dot D (readX p)) ∧
      (∀ v, LP.Dual (matrix R) D v → dot (rhs R B) (readY (labels ix R) p.2) ≤ dot (rhs R B) v) := by
  rw [graph_equiv] at h
  exact Poly.sound h
end Directed.Emit
