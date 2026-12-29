import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Equal-length base paths. A supporting functional exposes each direction.
    The rounded score can increase by at most one along an edge. A full
    increase *into* the selected path forces the edge to belong to it. -/
namespace AdditiveLB

structure Base (V P : Type) (k : ℕ) where
  pos : P → ℕ → V
  score : P → V → ℕ
  step : P → ℕ
  positive : ∀ p, 0 < step p
  straight : ∀ p i, i ≤ k → score p (pos p i) = score p (pos p 0) + i * step p
  bound : ∀ p q i, i < k → score p (pos q (i+1)) ≤ score p (pos q i) + step p
  mono : ∀ p q i, i < k → score p (pos q i) ≤ score p (pos q (i+1))
  owner : ∀ p q i j, i < k → j ≤ k → pos q (i+1) = pos p j →
    score p (pos q (i+1)) = score p (pos q i) + step p → q = p

namespace Base
variable {V P : Type} {k : ℕ} (B : Base V P k)
open Classical
noncomputable section

private theorem canRound (p : P) (x : V) :
    ∃ i, B.score p x ≤ B.score p (B.pos p 0) + i * B.step p :=
  ⟨B.score p x, le_trans (Nat.le_mul_of_pos_right _ (B.positive p)) (Nat.le_add_left _ _)⟩

def rank (p : P) (x : V) : ℕ := Nat.find (B.canRound p x)

theorem rank_le (p : P) (x : V) (i : ℕ) :
    B.rank p x ≤ i ↔ B.score p x ≤ B.score p (B.pos p 0) + i * B.step p := by
  constructor
  · intro h
    exact le_trans (Nat.find_spec (B.canRound p x))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  · exact Nat.find_min' (B.canRound p x)

theorem rank_eq (p : P) (j : ℕ) (hj : j ≤ k) : B.rank p (B.pos p j) = j := by
  have iff (i : ℕ) : B.rank p (B.pos p j) ≤ i ↔ j ≤ i := by
    rw [B.rank_le, B.straight p j hj, Nat.add_le_add_iff_left,
      Nat.mul_le_mul_right_iff (B.positive p)]
  exact le_antisymm ((iff j).mpr le_rfl) ((iff _).mp le_rfl)

def bonus (p : P) (x : V) : ℕ :=
  if ∃ j, j ≤ k ∧ x = B.pos p j then 4 * B.rank p x else 0

def radius (k : ℕ) := 6*k+1

def level (p : P) (x : V) : ℕ := (radius k - 2) * B.rank p x + B.bonus p x

theorem bonus_le (p : P) (x : V) : B.bonus p x ≤ 4*k := by
  unfold bonus
  split
  · rename_i h
    obtain ⟨j,hj,rfl⟩ := h
    rw [B.rank_eq p j hj]
    omega
  · omega

theorem level_pos (p : P) (j : ℕ) (hj : j ≤ k) (hk : 0 < k) :
    B.level p (B.pos p j) = (radius k + 2)*j := by
  unfold level bonus
  rw [ite_eq_left (show ∃ i, i ≤ k ∧ B.pos p j = B.pos p i from ⟨j,hj,rfl⟩),
    B.rank_eq p j hj, ← Nat.add_mul]
  congr 1
  unfold radius
  omega

theorem reverse (p q : P) (i : ℕ) (hi : i < k) :
    B.level p (B.pos q i) + 2 ≤ B.level p (B.pos q (i+1)) + radius k := by
  have h : B.rank p (B.pos q i) ≤ B.rank p (B.pos q (i+1)) :=
    (B.rank_le _ _ _).mpr ((B.mono p q i hi).trans ((B.rank_le _ _ _).mp le_rfl))
  have := Nat.mul_le_mul_left (radius k - 2) h
  have := B.bonus_le p (B.pos q i)
  unfold level radius at *
  omega

theorem forward (p q : P) (i : ℕ) (hi : i < k) (hne : q ≠ p) :
    B.level p (B.pos q (i+1)) + 2 ≤ B.level p (B.pos q i) + radius k := by
  have h := B.bound p q i hi
  have g := (B.rank_le p (B.pos q i) _).mp le_rfl
  have r : B.rank p (B.pos q (i+1)) ≤ B.rank p (B.pos q i) + 1 := by
    rw [B.rank_le, Nat.add_mul, one_mul]
    omega
  by_cases he : B.rank p (B.pos q (i+1)) ≤ B.rank p (B.pos q i)
  · have := Nat.mul_le_mul_left (radius k - 2) he
    have := B.bonus_le p (B.pos q (i+1))
    unfold level radius at *
    omega
  have off : ¬∃ j, j ≤ k ∧ B.pos q (i+1) = B.pos p j := by
    rintro ⟨j,hj,e⟩
    have t := congrArg (B.rank p) e
    rw [B.rank_eq p j hj] at t
    have ej : j = B.rank p (B.pos q i) + 1 := by omega
    apply hne (B.owner p q i j hi hj e ?_)
    have a := congrArg (B.score p) e
    rw [B.straight p j hj, ej, Nat.add_mul, one_mul] at a
    omega
  have eq : B.bonus p (B.pos q (i+1)) = 0 := ite_eq_right off
  unfold level
  rw [eq]
  have t := Nat.mul_le_mul_left (radius k - 2) r
  rw [Nat.mul_add, Nat.mul_one] at t
  unfold radius at *
  omega
end
end Base
end AdditiveLB
