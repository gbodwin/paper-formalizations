import DirectedFlowCutGap.MeasuredFactorRounds

/-! Read the original weight table against the prepared adjacency.
Only actual residual arcs contribute to the horizon mass. -/
namespace DirectedFlowCutGap.MeasuredResidualRounds

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RawNonnegativeRational (Code)
open BinaryEdgeFamilyArithmetic (originals originals_value originals_width originals_paid
  sums sums_weight sums_bounds sums_paid sumBudget)
open MeasuredFactorRounds (compute compute_eq compute_paid)

variable {n : ℕ}

private def input (B : Adjacency n) (w : Weights n) : RandomizedEdgeFamily.Input n :=
  ⟨B,w,0,0,.mass⟩

def mass (B : Adjacency n) (w : Weights n) : Code × ℕ :=
  let stored := originals (input B w)
  let total := sums stored.1 stored.1
  (total.1.weight,stored.2+total.2+2)

theorem mass_eq (B : Adjacency n) (w : Weights n) :
    (mass B w).1.value = originalTotal B w := by
  simp only [mass,sums_weight,originals_value,input,originalTotal]

def run (B : Adjacency n) (w : Weights n) (N b : ℕ) : ℕ × ℕ :=
  let total := mass B w
  let T := compute N b total.1
  (T.1,total.2+T.2+2)

theorem run_eq (B : Adjacency n) (w : Weights n) (N b : ℕ) :
    (run B w N b).1 = RationalWeakFamily.factorRounds N (originalTotal B w) b := by
  simp only [run,compute_eq,mass_eq]

def width {R : Type*} [Semiring R] (x : R) := x*x*(x+1)+x*(x*(2*x))+5*x

def budget {R : Type*} [Semiring R] (x : R) :=
  x*x*(40*(x+1)^2)+8*(x*x)+4+sumBudget x x+2+
    MeasuredFactorRounds.budget (width x)+2

attribute [local irreducible] sums originals in
theorem run_paid {a m x : ℕ} (B : Adjacency n) (w : Weights n)
    (dim : n ≤ x) (inside : a ≤ n) (scale : m ≤ 2*x)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] x) :
    (run B w (n*(a*m)) (5*a)).2 ≤ budget x := by
  have stored := originals_width (input B w) fit
  have raw : (mass B w).1.Bounded (n*n*(x+1)) := (sums_bounds _ _ stored stored).1
  have total := Code.bounded_mono raw (show n*n*(x+1) ≤ width x from
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul dim dim)).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have N : (n*(a*m)).size ≤ width x :=
    (Nat.size_le.mpr (n*(a*m)).lt_two_pow_self).trans
      ((Nat.mul_le_mul dim (Nat.mul_le_mul (inside.trans dim) scale)).trans
        ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
  have b : (5*a).size ≤ width x :=
    (Nat.size_le.mpr (5*a).lt_two_pow_self).trans
      ((Nat.mul_le_mul_left 5 (inside.trans dim)).trans (Nat.le_add_left ..))
  have paid := compute_paid N b total
  have read := originals_paid (input B w) fit
  have fee := sums_paid _ _ stored stored
  have read_le : (originals (input B w)).2 ≤ x*x*(40*(x+1)^2)+8*(x*x)+4 := by
    refine read.trans ?_
    gcongr
  have add_le : sumBudget n x ≤ sumBudget x x := by
    unfold sumBudget BinaryRawRational.budget BinaryVertexReductionArithmetic.aggregateWidth
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add read_le (fee.trans add_le)) 2) paid) 2

open Polynomial in
noncomputable def polynomial : Polynomial ℕ := X*budget X

theorem polynomial_eval (x : ℕ) : polynomial.eval x = x*budget x := by
  simp only [polynomial,budget,width,sumBudget,BinaryVertexReductionArithmetic.aggregateWidth,
    BinaryRawRational.budget,MeasuredFactorRounds.budget,MeasuredFactorRounds.span,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]

end DirectedFlowCutGap.MeasuredResidualRounds
