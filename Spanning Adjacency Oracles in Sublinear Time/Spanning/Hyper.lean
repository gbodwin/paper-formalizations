import Spanning.Tail
import Mathlib.Data.Finset.Powerset

/-! Claim 4.3, printed p. 15. Exact hypergeometric tail without independence
of the incident-edge selection indicators. -/
namespace Spanning
open Finset

theorem choose_power {f n : ℕ} (h : f ≤ n) (k : ℕ) :
    f.choose k * n^k ≤ n.choose k * f^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have dec : (f-k)*n ≤ (n-k)*f := by
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm f n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    calc
      _ = (f.choose (k+1) * (k+1)) * n^(k+1) := by ring
      _ = f.choose k * n^k * ((f-k)*n) := by rw [Nat.choose_succ_right_eq]; ring
      _ ≤ n.choose k * f^k * ((n-k)*f) := Nat.mul_le_mul ih dec
      _ = (n.choose (k+1) * (k+1)) * f^(k+1) := by rw [Nat.choose_succ_right_eq]; ring
      _ = _ := by ring

variable {A : Type} [DecidableEq A]

def draw (E : Finset A) (k : ℕ) := E.powersetCard (min k E.card)

omit [DecidableEq A] in
theorem draw_live (E : Finset A) (k : ℕ) : (draw E k).Nonempty :=
  powersetCard_nonempty.mpr (min_le_right ..)

theorem draw_miss {E S : Finset A} (sub : S ⊆ E) (live : S.Nonempty)
    {d : ℕ} (pos : 0 < d) (bound : (E \ S).card ≤ d*S.card) (j : ℕ) :
    2^j * ((draw E (d*j)).filter fun T => Disjoint T S).card ≤ (draw E (d*j)).card := by
  have eq : ((draw E (d*j)).filter fun T => Disjoint T S) =
      (E \ S).powersetCard (min (d*j) E.card) := by
    ext T
    simp only [draw,mem_filter,mem_powersetCard,subset_sdiff, and_assoc, and_comm]
  rw [eq,draw,card_powersetCard,card_powersetCard]
  have card := card_sdiff_add_card_eq_card sub
  have spos := card_pos.mpr live
  rcases le_total (d*j) E.card with a|a
  · rw [min_eq_left a]
    have b := amplify_misses pos bound j
    rw [card] at b
    have p : 0 < E.card := by omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d*j) p)
    calc
      _ = 2^j * ((E \ S).card.choose (d*j) * E.card^(d*j)) := by ring
      _ ≤ 2^j * (E.card.choose (d*j) * (E \ S).card^(d*j)) :=
        Nat.mul_le_mul_left _ (choose_power (by omega) _)
      _ = E.card.choose (d*j) * (2^j * (E \ S).card^(d*j)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ b
  · rw [min_eq_right a,Nat.choose_eq_zero_of_lt (show (E \ S).card < E.card by omega)]
    simp

end Spanning
