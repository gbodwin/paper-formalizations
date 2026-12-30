import Hierarchy.Box
import Hierarchy.Product
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-! Finite size analysis. Depth k here corresponds to k+1 in the paper.
m is the digit base, h the initial dimension, r = 2ℓ−1. -/
set_option autoImplicit false
namespace Hierarchy
open Geometry Fintype
variable {h m r k t : ℕ}

def digits (h : ℕ) : ℕ → ℕ
  | 0 => h
  | k+1 => 2*digits h k + 3

def cost (h k : ℕ) := (2^(k+1)-1)*(h+3)
def demand (h k : ℕ) := 2^(k+1)*h
def overhead (h k : ℕ) := 4*digits h k + k + 10
def length (r k : ℕ) := (k*(r+1)+1)*r^k

theorem digits_eq (h k : ℕ) : digits h k + 3 = 2^k*(h+3) := by
  induction k with
  | zero => simp [digits]
  | succ k ih => rw [digits, pow_succ]; nlinarith

theorem digits_le (h k : ℕ) : digits h k ≤ cost h k := by
  have := digits_eq h k
  unfold cost
  rw [pow_succ, Nat.sub_mul, Nat.one_mul]
  have h1 : 0 < 2^k := by positivity
  have := Nat.mul_le_mul_right (h+3) (show 1 ≤ 2^k from h1)
  apply Nat.le_sub_of_add_le; nlinarith

theorem digits_ge (h k : ℕ) : 2^k*h ≤ digits h k := by
  have := digits_eq h k
  have h1 : 0 < 2^k := by positivity
  nlinarith

theorem cost_step (h k : ℕ) : 1 + (2*digits h k+3) + cost h k ≤ cost h (k+1) := by
  have he : cost h (k+1) = 2^(k+1)*(h+3) + cost h k := by
    unfold cost
    rw [pow_succ 2 (k+1), show 2^(k+1)*2-1 = 2^(k+1) + (2^(k+1)-1) by
      have : 0 < 2^(k+1) := by positivity
      omega, Nat.add_mul]
  rw [he, pow_succ]
  nlinarith [digits_eq h k]

theorem length_step (r k : ℕ) :
    Product.dist (length r k) (r^k) r = length r (k+1) := by
  unfold Product.dist length
  ring

theorem seed_card (h m : ℕ) : card (Seed h m) = m^(2*h)*m^2 := by
  simp [Seed, Box, Axis]

theorem field_card (h m r : ℕ) :
    card (Field h m (r+1)) = (r+2)^(2*h+1)*(2*h+1)*m^(2*h+2) := by
  simp only [Geometry.Field, Box, Axis, card_prod, card_fun, card_fin, card_bool, mul_pow,
    pow_add, pow_one]
  ring

theorem field_le (hs : (r+2)^overhead h k ≤ m) :
    card (Field (digits h k) m (r+1)) ≤ m^(2*digits h k+3) := by
  rw [field_card, show 2*digits h k+3 = 1+(2*digits h k+2) by omega, pow_add m 1, pow_one]
  apply Nat.mul_le_mul_right
  have h1 := (show 2*digits h k+1 < 2^(2*digits h k+1) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (show 2 ≤ r+2 by omega) _)
  apply le_trans (Nat.mul_le_mul_left _ h1)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by omega) (show _ ≤ overhead h k by unfold overhead; omega)).trans hs

theorem field_ge (h m : ℕ) (r : ℕ) :
    m ≤ card (Field h m (r+1)) := by
  rw [field_card]
  exact (Nat.le_self_pow (show 2*h+2 ≠ 0 by omega) m).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem overhead_le (hs : (r+2)^overhead h k ≤ m) :
    (r+2)*(r*r^k+3) ≤ m := by
  have a : r*r^k ≤ (r+2)^(k+1) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_left (by omega) _
  have b : (r+2)^(k+1) ≤ (r+2)^(k+3) := Nat.pow_le_pow_right (by omega) (by omega)
  have c : 3 ≤ (r+2)^(k+3) := by
    have hh := Nat.pow_le_pow_left (show 2 ≤ r+2 by omega) 3
    exact (show 3 ≤ 2^3 by decide).trans (hh.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have e : r*r^k + 3 ≤ (r+2)^(k+4) := by rw [pow_succ]; nlinarith
  apply le_trans (Nat.mul_le_mul_left _ e)
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega) (show _ ≤ overhead h k by unfold overhead; omega)).trans hs

theorem node_card (P V X : Type) [Fintype P] [Fintype V] [Fintype X] (r t : ℕ) :
    card (Product.Node P V X r t) =
      (r+2)*(card X*(card V+1)) + (r+1)*(card X*card P)*(r*t+1) := by
  simp [Product.Node, Product.Stage, Product.Wire]

theorem node_le {P V X : Type} [Fintype P] [Fintype V] [Fintype X]
    (hm : 0 < m) (hs : (r+2)^overhead h k ≤ m)
    (hp : card P ≤ m^digits h k) (hv : card V ≤ m^cost h k)
    (hx : card X ≤ m^(2*digits h k+3)) :
    card (Product.Node P V X r (r^k)) ≤ m^cost h (k+1) := by
  rw [node_card]
  have hp' := hp.trans (Nat.pow_le_pow_right hm (digits_le h k))
  have hv' : card V+1 ≤ 2*m^cost h k := by
    have : 0 < m^cost h k := by positivity
    omega
  calc
    _ ≤ (r+2)*(card X*(2*m^cost h k)) + (r+2)*(card X*m^cost h k)*(r*r^k+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv'))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hp')))
    _ = (r+2)*(r*r^k+3)*card X*m^cost h k := by ring
    _ ≤ m*m^(2*digits h k+3)*m^cost h k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (overhead_le hs) hx)
    _ ≤ _ := by
      rw [← pow_succ', ← pow_add, Nat.add_comm _ 1]
      exact Nat.pow_le_pow_right hm (cost_step h k)

end Hierarchy
