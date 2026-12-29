import ShortcutComm.Scale

/-! The exponent in Lemma 24 and Theorem 25, and the exact rounded
path budget. The auxiliary dimension d is c-1, including d = 0. -/

namespace ShortcutComm
noncomputable section

def target (c n D : ℕ) : ℝ :=
  (n:ℝ) ^ (2 * (c:ℝ) / (c+1)) / (D:ℝ)^(c-1)

namespace Budget

def root (k m : ℕ) : ℝ := (m:ℝ) ^ (k:ℝ)⁻¹

theorem root_nonneg (k m : ℕ) : 0 ≤ root k m := Real.rpow_nonneg (by positivity) _

theorem root_pow {k : ℕ} (hk : k ≠ 0) (m : ℕ) : root k m ^ k = m :=
  Real.rpow_inv_natCast_pow (by positivity) hk

theorem root_ge {d n : ℕ} (hn : 8^(d+2) ≤ n) : 8 ≤ root (d+2) n := by
  apply le_of_pow_le_pow_left₀ (by omega : d+2 ≠ 0) (root_nonneg _ _)
  rw [root_pow (by omega)]
  exact_mod_cast hn

theorem target_eq (d n D : ℕ) :
    target (d+1) n D = (root (d+2) n ^ 2)^(d+1) / (D:ℝ)^d := by
  unfold target root
  rw [Nat.add_sub_cancel, ← pow_mul, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  congr 2
  ring

variable {d n D : ℕ} {δ N : ℝ}

/-- The parameter before taking the (d+1)-st power. -/
def step (δ N : ℝ) (D : ℕ) := δ * N^2 / D

theorem scale_step (δ : ℝ) (d n D : ℕ) :
    (root (d+2) n)^2 * (step δ (root (d+2) n) D)^d = δ^d * target (d+1) n D := by
  rw [target_eq,step,div_pow,mul_pow,pow_succ]
  ring

theorem cost_step (δ : ℝ) (d n : ℕ) (hD : 1 ≤ D) :
    (step δ (root (d+2) n) D)^(d+1) * D = δ^(d+1) * target (d+1) n D := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hD)
  rw [pow_succ,pow_succ,mul_right_comm (δ^d) δ,
      ← scale_step, step]
  field_simp

theorem round (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hn : 8 ≤ N) (hD : 1 ≤ D) (d : ℕ) :
    ∃ P : ℕ, 1 ≤ P ∧ (P:ℝ) ≤ (step δ N D)^(d+1) + 1 ∧
      step δ N D ≤ root (d+1) P ∧ root (d+1) P ≤ N^2 := by
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hd' : 0 < (D:ℝ) := by linarith
  have hn' : 2 ≤ N^2 := by nlinarith
  let T := step δ N D
  have ht : 0 < T := by unfold T step; positivity
  have ht' : T ≤ N^2 / 2 := by
    rw [show T = δ*N^2/D from rfl, div_le_iff₀ hd']
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hδ' (sq_nonneg N)])
      (le_mul_of_one_le_right (show 0 ≤ N^2/2 by positivity) hd)
  let P := ⌈T^(d+1)⌉₊
  have hp : T^(d+1) ≤ (P:ℝ) := Nat.le_ceil _
  have hp' : (P:ℝ) ≤ T^(d+1) + 1 := (Nat.ceil_lt_add_one (pow_nonneg ht.le _)).le
  refine ⟨P,Nat.ceil_pos.mpr (pow_pos ht _),hp',?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by omega : d+1 ≠ 0) (root_nonneg _ _)
    rw [root_pow (by omega)]
    exact hp
  · apply le_of_pow_le_pow_left₀ (by omega : d+1 ≠ 0) (sq_nonneg _)
    rw [root_pow (by omega)]
    have hg : 1 ≤ (N^2)^d := one_le_pow₀ (by linarith)
    have hb := mul_le_mul ht' (pow_le_pow_left₀ ht.le
      (show T ≤ N^2 by linarith) d) (pow_nonneg ht.le _) (by positivity)
    rw [pow_succ] at hp' ⊢
    nlinarith

end Budget
end
end ShortcutComm
