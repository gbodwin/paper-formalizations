import Spanning.Avoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Simultaneous misses over independent uniform subsets of different
adjacency lists. Rows with no targets need no degree bound. -/
namespace Spanning
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {M k j : ℕ}

def massRows (S : V → Finset V) := ∑ v, (S v).card

def emptyRows (G : Graph V) (S : V → Finset V) (k : ℕ) :=
  Fintype.piFinset fun v => avoid (nb G v) (S v) k

theorem rows_ratio (S : V → Finset V)
    (sub : ∀ v, S v ⊆ nb G v)
    (cap : ∀ v, (S v).Nonempty → (nb G v).card ≤ M) (k : ℕ) :
    (emptyRows G S k).card * M^(massRows S) ≤
      (pool G k).card * (M-k)^(massRows S) := by
  rw [emptyRows,pool,Fintype.card_piFinset,Fintype.card_piFinset,massRows,
    ← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  exact fun v _ => avoid_row (sub v) (cap v) k

theorem rows_miss (S : V → Finset V)
    (sub : ∀ v, S v ⊆ nb G v)
    (cap : ∀ v, (S v).Nonempty → (nb G v).card ≤ M)
    (mp : 0 < M) (jp : 0 < j) (large : M*j ≤ massRows S*k) :
    2^j * (emptyRows G S k).card ≤ (pool G k).card := by
  have p : 0 < massRows S := Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at large
    exact (Nat.not_le_of_lt (Nat.mul_pos mp jp)) large)
  have b := Color.power_bound p jp large
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := massRows S) mp)
  calc
    _ = 2^j * ((emptyRows G S k).card * M^(massRows S)) := by ring
    _ ≤ 2^j * ((pool G k).card * (M-k)^(massRows S)) :=
      Nat.mul_le_mul_left _ (rows_ratio S sub cap k)
    _ = (pool G k).card * (2^j * (M-k)^(massRows S)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b

end Spanning
