import Weak.Idle
noncomputable section
namespace Directed.Grid
open Finset Adaptive Maker
variable {L : ℕ} [NeZero L]
def n (L : ℕ) := Fintype.card (Node L)

omit [NeZero L] in
theorem rangeL (h : 32 ≤ L) : L ≤ n L ∧ n L ≤ L^3 ∧ n L < 2^L := by
  rw [n,nodes]
  have h1 : 3*L^2+2 ≤ 4*L^2 := by nlinarith
  refine ⟨by nlinarith,h1.trans (by nlinarith [Nat.mul_le_mul_right (L^2) h]),h1.trans_lt ?_⟩
  clear h1
  induction L,h using Nat.le_induction with
  | base => decide
  | succ i u ih =>
    rw [pow_succ]
    exact lt_of_le_of_lt (by nlinarith : 4*(i+1)^2 ≤ 4*i^2*2) (by omega)

omit [NeZero L] in
theorem logs (h : 32 ≤ L) : 1 ≤ logTwo (n L) ∧ logTwo (n L) < L := by
  have q := rangeL h
  have j : 2 ≤ n L := by omega
  have k : (1:ℝ)/1 ≤ logTwo (n L) :=
    le_csSup (bounded _) ⟨1,1,by decide,by simpa using j,by simp⟩
  exact ⟨by simpa using k,by simpa using
    (log_spec (n:=n L) (by omega) L 1).mpr (by simpa using q.2.2)⟩

theorem duration_gap (h : 32 ≤ L) {P : Finset (Pair (Node L))} (d : dense P) :
    (n L:ℝ) * ((P.card:ℝ)^2 * (n L:ℝ)^3) <
      (P.card:ℝ)^2 * W P univ opt ^ 2 * (L:ℝ)^3 := by
  have pos : (32:ℝ) ≤ L := by exact_mod_cast h
  have a : (n L:ℝ) ≤ 4*(L:ℝ)^2 := by rw [n,nodes]; push_cast; nlinarith
  have u := many d
  have l := NeZero.pos L
  have q : (0:ℝ) < P.card := Nat.cast_pos.mpr ((show 0 < L^4 by positivity).trans_le u.2)
  have t : (n L:ℝ)^4 < W P univ opt ^ 2 * (L:ℝ)^3 := by
    apply (pow_le_pow_left₀ (by positivity) a 4).trans_lt
    calc
      _ = ((L:ℝ)^4)^2 * 256 := by ring
      _ < ((L:ℝ)^4)^2 * L^3 := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) pos 3)
      _ ≤ _ := by have := u.1; gcongr
  linarith only [mul_lt_mul_of_pos_left t (pow_pos q 2)]

omit [NeZero L] in
theorem prob_gap (h : 32 ≤ L) (p q : ℝ)
    (e : ((pairs L).card:ℝ)*p = 1) (f : ((rest L).card:ℝ)*q = 1/L) :
    1 ≤ (n L:ℝ)^5 * (p*q) := by
  have l := rangeL h
  have t : (0:ℝ) < L := Nat.cast_pos.mpr (by omega)
  have m : 0 < p := pos_of_mul_pos_right (by rw [e]; norm_num) (by positivity)
  have u : 0 < q := pos_of_mul_pos_right (by rw [f]; positivity) (by positivity)
  have bound (P : Finset (Pair (Node L))) : (P.card:ℝ) ≤ (n L:ℝ)^2 := by
    exact_mod_cast (card_le_univ P).trans_eq (by simp [Pair,n,pow_two])
  have y : (L:ℝ) ≤ n L := by exact_mod_cast l.1
  calc
    1 = (L:ℝ) * ((pairs L).card*p) * ((rest L).card*q) := by rw [e,f]; field_simp
    _ ≤ (n L:ℝ) * ((n L:ℝ)^2*p) * ((n L:ℝ)^2*q) := by gcongr <;> apply bound
    _ = _ := by ring
end Directed.Grid
