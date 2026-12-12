import DirectedFlowCutGap.TotalMassClipping
import DirectedFlowCutGap.BinaryEdgeFamilyArithmetic

/-! One binary sum of products yields the mass and the positive
arc count. Each nonzero entry is paired with its reciprocal. -/
namespace DirectedFlowCutGap.MeasuredAutomaticMass

open scoped NNRat BigOperators
open RawNonnegativeRational (Code)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalPositiveArcEdgeFamily (positiveArcs count)
open BinaryEdgeFamilyArithmetic (Row read Fits originals originals_value originals_width originals_paid
  sums sums_weight sums_objective sums_bounds sums_paid sumBudget)
open BinaryVertexReductionArithmetic (batch batch_value batch_paid)

private def input {n : ℕ} (A : Adjacency n) (w : Weights n) : RandomizedEdgeFamily.Input n :=
  ⟨A,w,0,0,.mass⟩

def reciprocals {n : ℕ} (row : Row n) : Row n × ℕ :=
  batch fun i : Fin (n*n) => BinaryRawRational.div Code.one row[i.val]

theorem reciprocals_value {n : ℕ} (row : Row n) (e : Edge n) :
    (read (reciprocals row).1 e).value = (read row e).value⁻¹ := by
  simp only [reciprocals,BinaryEdgeFamilyArithmetic.read,batch_value,Vector.getElem_ofFn,
    BinaryRawRational.div_value,Code.value_div,Code.value_one,one_div]

theorem reciprocals_paid {n B : ℕ} {row : Row n} (fit : Fits row B) :
    Fits (reciprocals row).1 B ∧
    (reciprocals row).2 ≤ n*n*BinaryRawRational.budget B+8*(n*n)+4 := by
  constructor
  · intro i
    simp only [reciprocals,batch_value,Vector.getElem_ofFn,BinaryRawRational.div_value]
    simpa only [Nat.zero_add] using Code.bounded_div Code.bounded_one (fit i)
  · exact batch_paid _ (fun i =>
      BinaryRawRational.div_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le B)) (fit i))

private def clamp (q : Code) : Code × ℕ :=
  let tiny := BinaryRawRational.le q Code.one
  (if tiny.1 then Code.one else q,tiny.2+3)

private theorem clamp_value (q : Code) : (clamp q).1.value = max 1 q.value := by
  simp only [clamp,BinaryRawRational.le_value,Code.le_eq_true,Code.value_one]
  split
  · rename_i le
    rw [Code.value_one,max_eq_left le]
  · rename_i lt
    rw [max_eq_right (le_of_not_ge lt)]

def compute {n : ℕ} (A : Adjacency n) (w : Weights n) : (Code × Code) × ℕ :=
  let row := originals (input A w)
  let other := reciprocals row.1
  let totals := sums row.1 other.1
  let c := clamp totals.1.objective
  ((totals.1.weight,c.1),row.2+other.2+totals.2+c.2+4)

theorem mass_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (compute A w).1.1.value = originalTotal A w := by
  simp only [compute,sums_weight,originals_value,input,originalTotal]

private theorem objective {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (∑ e : Edge n, (originalWeight A w e)⁻¹ * originalWeight A w e) =
      ((positiveArcs A w).card : ℚ≥0) := by
  calc
    _ = ∑ e : Edge n, if 0 < originalWeight A w e then (1 : ℚ≥0) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hit : 0 < originalWeight A w e
      · rw [ite_eq_left hit,inv_mul_cancel₀ hit.ne']
      · have zero := le_antisymm (le_of_not_gt hit) (zero_le : 0 ≤ originalWeight A w e)
        rw [ite_eq_right hit,zero,mul_zero]
    _ = _ := by simp only [← Finset.sum_filter,positiveArcs,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem count_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (compute A w).1.2.value = (count A w : ℚ≥0) := by
  simp only [compute,clamp_value,sums_objective,reciprocals_value,originals_value,input,
    objective,count,Nat.cast_max,Nat.cast_one]

def width {R : Type*} [Semiring R] (n B : R) : R := n*n*(2*B+1)+1

def budget {R : Type*} [Semiring R] (n B : R) : R :=
  n*n*(40*(B+1)^2)+8*(n*n)+4+(n*n*BinaryRawRational.budget B+8*(n*n)+4)+
    sumBudget n B+(BinaryRawRational.budget (width n B)+3)+4

attribute [local irreducible] sums originals reciprocals in
theorem compute_paid {n B : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) :
    (compute A w).1.1.Bounded (width n B) ∧ (compute A w).1.2.Bounded (width n B) ∧
    (compute A w).2 ≤ budget n B := by
  let row := (originals (input A w)).1
  have f : Fits row B := originals_width (input A w) fit
  obtain ⟨r,second⟩ := reciprocals_paid f
  obtain ⟨weight,cost⟩ := sums_bounds _ _ f r
  have third := sums_paid _ _ f r
  have obj := Code.bounded_mono cost (show n*n*(2*B+1) ≤ width n B from Nat.le_succ _)
  have one := Code.bounded_mono Code.bounded_one (Nat.zero_le (width n B))
  refine ⟨Code.bounded_mono weight ?_,?_,?_⟩
  · unfold width
    refine le_trans ?_ (Nat.le_succ _)
    exact Nat.mul_le_mul_left _ (by omega)
  · simp only [compute,clamp]
    split
    · exact one
    · exact obj
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (originals_paid (input A w) fit) second) third)
      (Nat.add_le_add_right (BinaryRawRational.le_paid obj one) 3)) 4

end DirectedFlowCutGap.MeasuredAutomaticMass
