import Directed.Trial
noncomputable section
namespace Directed.Adaptive
open Finset

def H : ℕ → ℝ
  | 0 => 0
  | n+1 => H n + 1/((n:ℝ)+1)

theorem H_nn (n : ℕ) : 0 ≤ H n := by
  induction n with
  | zero => simp [H]
  | succ n ih => rw [H]; positivity

theorem H_mono : Monotone H :=
  monotone_nat_of_le_succ (fun n => by rw [H]; exact le_add_of_nonneg_right (by positivity))

theorem H_delta (n k : ℕ) : H (n+k) ≤ H n + k/((n:ℝ)+1) ∧
    (k:ℝ) ≤ ((n:ℝ)+k)*(H (n+k)-H n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1/((n:ℝ)+k+1) ≤ 1/(n+1:ℝ) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 := H_mono (Nat.le_add_right n k)
    have h3 : ((n:ℝ)+k+1)*(1/(n+k+1:ℝ)) = 1 := by field_simp
    rw [← Nat.add_assoc,H,Nat.cast_add,Nat.cast_succ]
    constructor
    · rw [add_div]; linarith only [ih.1,h1]
    · linarith only [ih.2,h2,h3]

theorem H_le {n d : ℕ} (h : n ≤ 2^d) : H n ≤ (d:ℝ)+1 := by
  apply (H_mono h).trans
  clear h
  induction d with
  | zero => simp [H]
  | succ d ih =>
    have he := (H_delta (2^d) (2^d)).1
    have hu : (↑(2^d:ℕ):ℝ)/(↑(2^d:ℕ)+1:ℝ) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [pow_succ,mul_two,Nat.cast_succ]
    linarith only [ih,he,hu]

theorem H_drop {m n c : ℕ} (h : m+c ≤ n) :
    (c:ℝ) ≤ n*(H n-H m) := by
  have hh := (H_delta m (n-m)).2
  rw [Nat.add_sub_of_le (by omega),Nat.cast_sub (by omega)] at hh
  rw [show (m:ℝ)+((n:ℝ)-m) = n by ring] at hh
  exact (show (c:ℝ) ≤ n-m by rw [le_sub_iff_add_le]; exact_mod_cast (by omega : c+m ≤ n)).trans hh

def bank (D : ℕ) : ℝ := (3*D+1:ℝ)*(2*D+1:ℝ)

theorem bucket {W : ℝ} {D : ℕ} (h : 1 ≤ W) (he : W ≤ 2^(3*D)) :
    ∃ k ∈ range (3*D+1), 2^k ≤ W ∧ W < 2^k*2 := by
  have e : ∃ k : ℕ, W < 2^k*2 := ⟨3*D,by linarith⟩
  refine ⟨Nat.find e,mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' e
    (by linarith : W < 2^(3*D)*2))),?_,Nat.find_spec e⟩
  cases hk : Nat.find e with
  | zero => simpa
  | succ k =>
    rw [pow_succ]
    exact le_of_not_gt (Nat.find_min e (show k < Nat.find e by omega))
end Directed.Adaptive
