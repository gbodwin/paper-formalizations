import Directed.LiftJoint
namespace Directed.Potential
open Finset Height Poly
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) {k n : ℕ} {B : ℚ}

def numRows (n : ℕ) := n + (n + (n*n + 1))
def numCols (n : ℕ) := n + n
def jointRows (n : ℕ) := numRows n + (numCols n + 1)
def jointCols (n : ℕ) := numCols n + numRows n

def indexRow (ix : V ≃ Fin n) : Row V ≃ Fin (numRows n) :=
  let pair := (Equiv.prodCongr ix ix).trans finProdFinEquiv
  let tail := (Equiv.sumCongr pair (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let inner := (Equiv.sumCongr ix tail).trans finSumFinEquiv
  (Equiv.sumCongr ix inner).trans finSumFinEquiv

def indexCol (ix : V ≃ Fin n) : Col V ≃ Fin (numCols n) :=
  (Equiv.sumCongr ix ix).trans finSumFinEquiv

def indexJR (ix : V ≃ Fin n) : JointRow (Row V) (Col V) ≃ Fin (jointRows n) :=
  let tail := (Equiv.sumCongr (indexCol ix) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  (Equiv.sumCongr (indexRow ix) tail).trans finSumFinEquiv

def indexJC (ix : V ≃ Fin n) : JointCol (Row V) (Col V) ≃ Fin (jointCols n) :=
  (Equiv.sumCongr (indexCol ix) (indexRow ix)).trans finSumFinEquiv

theorem sizes (n : ℕ) : numRows n = n^2+2*n+1 ∧ numCols n = 2*n ∧
    jointRows n = n^2+4*n+2 ∧ jointCols n = n^2+4*n+1 := by
  unfold jointRows jointCols numRows numCols
  exact ⟨by ring,by ring,by ring,by ring⟩

omit [Fintype V] in
theorem ternary (r : Row V) (j : Col V) : UnitEntry (matrix G U b r j) := by
  rcases r with (i|i|⟨u,v⟩|⟨⟩)
  · simp only [matrix,atom]
    split <;> simp [UnitEntry]
  · simp only [matrix,atom]
    split <;> simp [UnitEntry]
  · simp only [matrix]
    split
    · cases j <;> simp [atom] <;> split_ifs <;> norm_num [UnitEntry]
    simp [UnitEntry]
  simp only [matrix,atom]
  split <;> simp [UnitEntry]

omit [Fintype V] in
theorem data_bound (h : Small k (4*B)) :
    DataBound (matrix G U b) (rhs G a B) cost k := by
  constructor
  · intro i j
    rcases ternary G U b i j with e|e|e <;> rw [e]
    · exact zero _
    · exact one _
    exact (one _).neg
  · rintro (i|i|j|_)
    · exact h
    · simp only [rhs,limit]
      split
      · exact zero _
      exact one _
    · exact zero _
    exact (one _).neg
  rintro (i|i)
  · exact (one _).neg
  exact zero _

omit [Fintype V] in
theorem encoding (B : ℚ) : DataBound (matrix G U b) (rhs G a B) cost (2 + bits B) :=
  data_bound G U a b (four.mul (input B))
end Directed.Potential
