import NotesBridgeCost
namespace NotesBridge.LP
open GraphRegularity GraphRegularity.PositiveSelector
variable {n : ℕ}

/-- Assemble all dense rows and the objective, then extract at most 2n
thresholds with a quadratic comparison scan for duplicates and two masks. -/
def setup (n : ℕ) := 16*(4*n+3*n^2+5)*(2*n+n^2+1) + 16*(2*n+1)^2
def compare (n : ℕ) := 32*(n*n+n+1)
def budget (n w T U : ℕ) :=
  T*(n+1)+(w^2*n^2)*(U+T*setup n) + (2*n*(w^2*n^2))*(T*compare n)
def price (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) (T U : ℕ) :=
  T*(n+1)+(requests d).length*(U+T*setup n) +
    (pool solve A d).length*(T*compare n)

theorem price_bound (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) (T U : ℕ) :
    price solve A d T U ≤ budget n (W d) T U := by
  unfold price budget
  rw [calls]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (count _ _ _)) _

/-- Separate unit costs for arithmetic and the external LP algorithm.
Only the numerical sum of weights is needed for the request schedule. -/
theorem priced {A : QMat n} {d : Fin n → ℕ} {L : Optimizer n}
    (hn : ∀ p, 0 ≤ A p) (hw : 0 < W d) (exactLP : Exact L) (T U : ℕ) :
    price (adapter L) A d T U ≤ budget n (W d) T U ∧
    ∃ D, select (adapter L) A d = some D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (matrix A) (costs d) C| ≤ |Layers.ratio (matrix A) (costs d) D| :=
  ⟨price_bound _ _ _ _ _,absolute hn (solves exactLP A d) hw⟩

end NotesBridge.LP
