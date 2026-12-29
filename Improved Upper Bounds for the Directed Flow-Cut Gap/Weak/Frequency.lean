import Weak.Update
namespace Directed.LDD
open Finset
variable {E : Type} [Fintype E] [DecidableEq E] {A : Finset E → Prop}
    {b : E → ℚ} {N L : ℕ} {pick : (E → ℚ) → Finset E}

theorem blocks {t : ℚ} {k : ℕ} (ht : 1 ≤ t) (u : (1+1/t)^k < 2^L) :
    (k:ℚ) ≤ 2*t*L := by
  have tp : 0 < t := zero_lt_one.trans_le ht
  have ge : (2:ℚ) ≤ (1+1/t)^⌈t⌉₊ := by
    have f := one_add_mul_le_pow (a:=1/t) (by linarith [one_div_pos.mpr tp]) ⌈t⌉₊
    have z : (1:ℚ) ≤ (⌈t⌉₊:ℚ)*(1/t) := by
      rw [one_div,← div_eq_mul_inv,one_le_div tp]
      exact Nat.le_ceil _
    linarith
  have n : k < ⌈t⌉₊ * L := by
    by_contra! big
    apply u.not_ge
    have x := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) ge L
    rw [← pow_mul] at x
    exact x.trans (pow_le_pow_right₀ (by linarith [one_div_pos.mpr tp]) big)
  have v := Nat.cast_le (α:=ℚ) |>.mpr n.le
  rw [Nat.cast_mul] at v
  exact v.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one tp.le]) (by positivity))

theorem uniform (hb : ∀ e, 0 ≤ b e) (hn : 0 < N) (o : Oracle A b pick)
    (low : ∀ e, b e ≠ 0 → 1 ≤ 2*N*b e)
    (upper : 4*N*(∑ e, b e) < (2:ℚ)^L) :
    let xs := series b N pick N
    xs.length = N ∧ (∀ X ∈ xs, A X) ∧
    ∀ e, (hits e xs:ℚ)/N ≤ 4*b e*L := by
  intro xs
  obtain ⟨l,v,f,t⟩ := potential hb hn o N le_rfl
  refine ⟨l,v,fun e => ?_⟩
  by_cases z : b e = 0
  · simp [xs,z,f e z]
  have np : (0:ℚ) < N := by exact_mod_cast hn
  have cap : bill (cost b N xs) b ≤ 2*∑ e, b e := by
    apply le_of_mul_le_mul_right _ np
    change bill (cost b N xs) b * _ ≤ _ at t
    linarith
  have ge := low e z
  have p := positive hb N xs
  have y := (single_le_sum (f:=fun i => cost b N xs i * b i)
    (fun i _ => mul_nonneg (p i) (hb i)) (mem_univ e)).trans cap
  have lim : cost b N xs e < 2^L := by
    nlinarith only [upper,mul_le_mul_of_nonneg_left ge (p e),
      mul_le_mul_of_nonneg_left y (show (0:ℚ) ≤ 2*N by positivity)]
  rw [cost,ite_eq_right z] at lim
  rw [div_le_iff₀ np]
  exact (blocks ge lim).trans_eq (by ring)

def levels (N : ℕ) (b : E → ℚ) := ⌈4*N*(∑ e, b e)⌉₊.log2 + 1

omit [DecidableEq E] in
theorem levels_spec (N : ℕ) (b : E → ℚ) :
    4*N*(∑ e, b e) < 2^levels N b := by
  apply lt_of_le_of_lt (Nat.le_ceil _)
  unfold levels
  exact_mod_cast Nat.lt_log2_self

theorem size (hb : ∀ e, 0 ≤ b e) (hn : 0 < N) (o : Oracle A b pick)
    (low : ∀ e, b e ≠ 0 → 1 ≤ 2*N*b e) :
    let xs := series b N pick N
    xs.length = N ∧ (∀ X ∈ xs, A X) ∧
    ∀ e, (hits e xs:ℚ)/N ≤ 4*b e*levels N b :=
  uniform hb hn o low (levels_spec N b)
end Directed.LDD
