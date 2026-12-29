import Spanning.ScanLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Semiring

namespace Spanning.Scan
open Finset Color Multi
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {n : ℕ} {G H : Graph (Vertex n)} {hn : 2 ≤ n} {r : K}

theorem round_cost (rp : 1 ≤ r) : (⌈r⌉₊ : K) ≤ 2*r := by
  have t := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
  linarith

omit [FloorSemiring K] in
theorem rescale {a b z t : K} (p : 0 < r) (h : r ≤ t)
    (b0 : 0 ≤ b) (bound : t*z ≤ t*a+b) : z ≤ a+b/r := by
  by_cases q : z ≤ a
  · exact q.trans (le_add_of_nonneg_right (div_nonneg b0 p.le))
  have c := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_ge q))
  rw [← sub_le_iff_le_add',le_div_iff₀ p]
  linarith

theorem delta_range (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) :
    0 < delta G hn (base m n) ∧ delta G hn (base m n) ≤ n := by
  have a : base m n ≤ n := by
    have q : 1 ≤ degreePower m := by cases m <;> decide
    exact Nat.find_min' (exists_root m n)
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < n) q)
  have c : minDegree G hn ≤ n := by
    let v : Vertex n := ⟨0,by omega⟩
    apply (min_lower G hn v).trans
    change (nb G v).card ≤ n
    simpa using card_le_univ (nb G v)
  exact ⟨(base_spec m hn).1.trans_le (le_max_left ..),max_le a c⟩

theorem degree_three (rp : 0 < r) (h : property G hn .three ⌈r⌉₊ H) :
    let L := (Nat.clog 2 n : K)
    let δ := (delta G hn (base .three n) : K)
    Spanner G H 3 ∧ (H.card : K) ≤ 4*(n:K)^2/δ+
      (L+1)*(2001*(n:K)^2*L/δ + 1000*(n:K)^2*L/r) := by
  intro L δ
  have dp : 0 < δ := Nat.cast_pos.mpr (delta_range G hn .three).1
  have dn : δ ≤ (n:K) := Nat.cast_le.mpr (delta_range G hn .three).2
  have lp : 1 ≤ L := by
    have t : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
    dsimp [L]
    exact_mod_cast t
  have dn' : δ*(n:K) ≤ (n:K)^2*L := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right dn (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) lp)
  have b := (Nat.cast_le (α := K)).mpr h.2
  simp only [totalBudget,budget,power] at b
  push_cast at b
  change (⌈r⌉₊:K)*δ*H.card ≤ 4*⌈r⌉₊*(n:K)^2+(L+1)*
    (⌈r⌉₊*δ*n+20*(n:K)^2*(100*L)*⌈r⌉₊+10*(n:K)^2*(100*L)*δ) at b
  refine ⟨h.1,?_⟩
  have g : δ*(H.card : K) ≤
      4*(n:K)^2+(L+1)*(δ*n+2000*(n:K)^2*L) + ((L+1)*1000*(n:K)^2*L*δ)/r := by
    apply rescale rp (Nat.le_ceil r) (by positivity)
    linarith
  have extra := mul_le_mul_of_nonneg_left dn' (show 0 ≤ L+1 by positivity)
  apply le_of_mul_le_mul_left _ dp
  field_simp
  field_simp at g
  have := mul_le_mul_of_nonneg_right extra rp.le
  linarith

end Spanning.Scan
