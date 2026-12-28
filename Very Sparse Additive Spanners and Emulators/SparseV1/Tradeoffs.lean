import SparseV1.Final
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SparseV1

noncomputable def param (n : ℕ) (a : ℝ) := ⌈(n : ℝ)^a⌉₊

theorem rounded {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    0 < param n a ∧ (param n a : ℝ) ≤ 2*(n : ℝ)^a := by
  have h1 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n from hn) : 1 ≤ (n : ℝ)) ha
  unfold param
  constructor
  · have h := h1.trans (Nat.le_ceil ((n : ℝ)^a))
    exact_mod_cast h
  · have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ (n : ℝ)^a)
    linarith

theorem product {n : ℕ} {a b : ℝ} (hn : 0 < n) (p q : ℕ)
    (h : a*p+b*q = 1) : n ≤ param n a ^ p * param n b ^ q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : ((n : ℝ)^a)^p * ((n : ℝ)^b)^q = n := by
    rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn',h,
      Real.rpow_one]
  have h' : (n : ℝ) ≤ (param n a : ℝ)^p * (param n b : ℝ)^q :=
    heq.symm.trans_le (mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)
      (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _) (by positivity) (by positivity))
  exact_mod_cast h'

theorem edge_round {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    (n : ℝ)*param n a ≤ 2*(n : ℝ)^((1:ℝ)+a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn',Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_left (rounded hn ha).2 hn'.le]

theorem distortion_round {n : ℕ} {a b c : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c = b*2+a) :
    (error n (rad (param n b) (param n a)) : ℝ) ≤
      (132*(scale n : ℝ)+562)*(n : ℝ)^c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n from hn) : 1 ≤ (n : ℝ))
    (show 0 ≤ c by linarith)
  have hd : (rad (param n b) (param n a) : ℝ) ≤ 8*(n : ℝ)^c := by
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) (rounded hn hb).2 2)
      (rounded hn ha).2 (by positivity) (by positivity)
    rw [hc,Real.rpow_add hn', show (n : ℝ)^(b*2) = ((n : ℝ)^b)^2 by
      simpa using Real.rpow_mul_natCast hn'.le b 2]
    unfold rad
    push_cast
    linarith
  unfold error fringe toll
  push_cast
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (scale n)),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (scale n))]

open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem first_tradeoff (G : SimpleGraph V) (n : ℕ) (hV : Fintype.card V = n) (hn : 0 < n)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    ∃ K s r, Spans G K s r ∧ (s : ℝ) ≤ 16*(n : ℝ)^((1:ℝ)+ε) ∧
      (r : ℝ) ≤ 6*(2*(scale n : ℝ)+8)*(n : ℝ)^((1:ℝ)/2-ε/2) := by
  subst n
  let n := Fintype.card V
  let b := 1/2-ε/2
  have hb : 0 ≤ b := by unfold b;linarith
  obtain ⟨hm,hb'⟩ := rounded hn hb
  have h := product (a := b) (b := ε) hn 2 1 (by unfold b;norm_num;ring)
  rw [sq,pow_one] at h
  obtain ⟨K,hK⟩ := theorem_one G _ _ (rounded hn lo).1 hm h
  refine ⟨K,_,_,hK,?_,?_⟩
  · push_cast;linarith [edge_round hn lo]
  · change (↑((2*scale n+8)*(3*param n b)) : ℝ) ≤ 6*(2*(scale n : ℝ)+8)*(n : ℝ)^b
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 2*scale n + 8 by positivity)]

theorem emulator_tradeoff (G : SimpleGraph V) (n : ℕ) (hV : Fintype.card V = n) (hn : 0 < n)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1/5) :
    ∃ E s r, Emulates G E s r ∧
      (s : ℝ) ≤ (16 + 20*(rounds n : ℝ)^2)*(n : ℝ)^((1:ℝ)+ε) ∧
      (r : ℝ) ≤ (132*(scale n : ℝ)+562)*(n : ℝ)^((1:ℝ)/3-2*ε/3) := by
  subst n
  let b := 1/6-5*ε/6
  have hb : 0 ≤ b := by unfold b;linarith
  have h := product (a := b) (b := ε) hn 6 5 (by unfold b;norm_num;ring)
  obtain ⟨E,hE⟩ := theorem_two G (rounded hn lo).1 (rounded hn hb).1 hn
    (h.trans_eq (by unfold threshold rad;ring))
  refine ⟨E,_,_,hE,?_,distortion_round hn lo hb (by unfold b;ring)⟩
  push_cast
  linarith [edge_round hn lo, mul_le_mul_of_nonneg_right (edge_round hn lo)
    (sq_nonneg (rounds (Fintype.card V) : ℝ))]

theorem second_tradeoff (G : SimpleGraph V) (n : ℕ) (hV : Fintype.card V = n) (hn : 0 < n)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1/4) :
    ∃ K s r, Spans G K s r ∧
      (s : ℝ) ≤ (16 + 48*(rounds n : ℝ))*(n : ℝ)^((1:ℝ)+ε) ∧
      (r : ℝ) ≤ (132*(scale n : ℝ)+562)*(n : ℝ)^((2:ℝ)/3-5*ε/3) := by
  subst n
  let b := 1/3-4*ε/3
  have hb : 0 ≤ b := by unfold b;linarith
  have h := product (a := b) (b := ε) hn 3 4 (by unfold b;norm_num;ring)
  obtain ⟨K,hK⟩ := theorem_three G (rounded hn lo).1 (rounded hn hb).1
    (h.trans_eq (by unfold threshold rad;ring))
  refine ⟨K,_,_,hK,?_,distortion_round hn lo hb (by unfold b;ring)⟩
  push_cast
  linarith [edge_round hn lo, mul_le_mul_of_nonneg_right (edge_round hn lo)
    (Nat.cast_nonneg (α := ℝ) (rounds (Fintype.card V)))]
end SparseV1
