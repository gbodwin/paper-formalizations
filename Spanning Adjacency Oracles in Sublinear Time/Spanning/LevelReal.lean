import Spanning.LevelRoot
import Mathlib.Algebra.Order.Floor.Semiring

namespace Spanning.Levels
open Finset
variable {n k Z B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {r ρ : K}

theorem quota_nat (zp : 0 < Z) (bp : 0 < B) (j : ℕ) :
    quota Z B j * B ≤ (6+3*j)*Z*B^2 := by
  rw [sq,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have a : Z ≤ Z*B := Nat.le_mul_of_pos_right _ bp
  have b : j ≤ j*Z*B := (Nat.le_mul_of_pos_right _ zp).trans
    (Nat.le_mul_of_pos_right _ bp)
  have c : j*Z ≤ j*Z*B := Nat.le_mul_of_pos_right _ bp
  unfold quota
  linarith

theorem scaled (h : 1 ≤ r) (hp : 1 ≤ ρ) (j : ℕ) :
    ((quota ⌈r⌉₊ ⌈ρ⌉₊ j * ⌈ρ⌉₊ : ℕ) : K) ≤ (48+24*j)*r*ρ^2 := by
  have a := zero_lt_one.trans_le h
  have b := zero_lt_one.trans_le hp
  have u : (⌈r⌉₊ : K) ≤ 2*r := by linarith [Nat.ceil_lt_add_one a.le]
  have v : (⌈ρ⌉₊ : K) ≤ 2*ρ := by linarith [Nat.ceil_lt_add_one b.le]
  apply (Nat.cast_le.mpr (quota_nat (Nat.ceil_pos.mpr a) (Nat.ceil_pos.mpr b) j)).trans
  push_cast
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left u (by positivity : (0:K) ≤ 6+3*j))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) v 2) (by positivity) (by positivity))
  exact le_of_eq (by ring)

def satisfies (I : Input n) (r ρ : K) (j : ℕ) (a : Tape n k) :=
  let p := plan I a
  let H := I.graph.filter fun e => lookup p e
  Spanner I.graph H (2*(k+1)-1) ∧ (H.card : K) ≤
    n*((k:K)+1+(48+24*j)*r*ρ^2)

theorem stretch_and_size (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ) :
    let j := Nat.clog 2 n*100
    (random (selection h) I k ⌈ρ⌉₊ j).prob (fun a => ¬satisfies I r ρ j a) ≤
      1/(n:K)^95 := by
  intro j
  apply le_trans _ (rooted I hn le (Nat.ceil_pos.mpr (zero_lt_one.trans_le hp))
    h e (Nat.le_ceil r))
  apply Law.prob_mono
  intro a bad ok
  apply bad
  refine ⟨ok.1,?_⟩
  apply (Nat.cast_le.mpr ok.2).trans
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add k,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (scaled h hp j) _) (Nat.cast_nonneg _)

end Spanning.Levels
