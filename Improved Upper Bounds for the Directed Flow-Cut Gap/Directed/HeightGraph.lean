import Directed.HeightGrid
namespace Directed.Height
open Finset Maker
variable {V : Type} [Fintype V] [LinearOrder V] {B L : ℚ}
  {U : Finset V} {u : V → ℚ} {k : ℕ}

def rows (n : ℕ) := n + 2^n
def coeffBits (n : ℕ) (L : ℚ) := bits L + 2*(n^2+1)
def exponent (n : ℕ) (L : ℚ) := allowance (rows n + n) (coeffBits n L)
def cutoff (n : ℕ) (L : ℚ) := 2 ^ exponent n L
def pool (n : ℕ) (L : ℚ) :=
  let h := cutoff n L
  (h+1)*(width h ^ n + width h ^ rows n)
def weightBits (n : ℕ) (L : ℚ) := max (bits L) (exponent n L + 1)

def index (R : Finset (Finset V)) (U : Finset V) (B : ℚ) (u : V → ℚ) :=
  stop (matrix R) (rhs R B) (fun _ => -1) (seed U u) (fun _ => 0)

omit [Fintype V] in
theorem matrix_bound (R : Finset (Finset V)) (h : Small k (4*B)) :
    DataBound (matrix R) (rhs R B) (fun _ => -1) k := by
  constructor
  · rintro (x|S) j
    · simp only [matrix,Sum.elim_inl]
      split
      · exact one _
      exact zero _
    simp only [matrix,Sum.elim_inr]
    split
    · exact (one _).neg
    exact zero _
  · rintro (x|S)
    · exact h
    exact (one _).neg
  exact fun _ => (one _).neg

omit [LinearOrder V] in
theorem dimension (R : Finset (Finset V)) :
    Fintype.card (V ⊕ ↥R) + Fintype.card V ≤ rows (Fintype.card V) + Fintype.card V :=
  Nat.add_le_add_right (row_count R) _

theorem graph_bound (R : Finset (Finset V)) (U : Finset V) (u : V → ℚ)
    (h : Small (coeffBits (Fintype.card V) L) (4*B)) :
    let s := index R U B u
    s ≤ cutoff (Fintype.card V) L ∧
    volume (V ⊕ ↥R) V s ≤ pool (Fintype.card V) L := by
  have le := stop_le (matrix_bound R h) (dimension R) (seed U u) (fun _ => 0)
  refine ⟨le,(volume_bound _ _ le).trans ?_⟩
  apply Nat.mul_le_mul_left
  rw [Nat.add_comm]
  apply Nat.add_le_add_left
  exact Nat.pow_le_pow_right (by unfold width; positivity) (row_count R)

theorem best_small (R : Finset (Finset V)) (U : Finset V)
    (h : Small (coeffBits (Fintype.card V) L) (4*B))
    (hu : ∀ j, Small (weightBits (Fintype.card V) L) (u j)) (j : V) :
    Small (weightBits (Fintype.card V) L) (best R U B u j) := by
  apply solve_le (matrix_bound R h) (dimension R) (le_max_right ..) _ _ j
  intro i
  unfold seed
  split
  · exact hu _
  exact zero _

theorem quick_small (G : V → V → Prop) [DecidableRel G] (U : Finset V)
    (h : Small (coeffBits (Fintype.card V) L) (4*B))
    (hu : ∀ j, Small (weightBits (Fintype.card V) L) (u j)) (a b j : V) :
    Small (weightBits (Fintype.card V) L) (quick G U B u a b j) := by
  unfold quick
  split
  · dsimp only
    split
    · dsimp only; split
      · split
        · exact one _
        exact zero _
      exact one _
    simp only [single]
    split
    · exact best_small _ U h hu _
    exact one _
  dsimp only
  split
  · exact zero _
  exact one _
end Directed.Height
