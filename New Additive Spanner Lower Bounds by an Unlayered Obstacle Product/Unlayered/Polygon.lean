import Unlayered.Fractions

/-! A convex lattice chain. Normals at vertex i separate the slopes on
either side with enough margin even after rounding to integers. -/
namespace Unlayered.Chain
open Finset
noncomputable section

def u (n i : ℕ) : ℤ := (select n i).1
def v (n i : ℕ) : ℤ := (select n i).2
def D (n : ℕ) : ℤ := 4*(n : ℤ)^2
def S (n i : ℕ) : ℤ := (ranked n i : ℤ) - 2
def X (n j : ℕ) := ∑ k ∈ range j, u n k
def Y (n j : ℕ) := ∑ k ∈ range j, v n k
def vector (n a j : ℕ) : ℤ × ℤ := ((a : ℤ) - X n j, Y n j)
def height (n a i j : ℕ) := D n * (vector n a j).1 + S n i * (vector n a j).2

variable {n i j : ℕ}

theorem components (hi : i < (codes n).card) :
    (1 ≤ u n i ∧ u n i ≤ n) ∧ (1 ≤ v n i ∧ v n i ≤ n) ∧ (n : ℤ) ≤ 8*v n i := by
  obtain ⟨hu,hv,_,hs⟩ := step_spec (selected hi).1
  unfold u v
  exact_mod_cast (show _ ∧ _ ∧ _ from ⟨hu,hv,hs⟩)

theorem slope (hi : i < (codes n).card) :
    (S n i+2)*v n i ≤ D n*u n i ∧ D n*u n i ≤ (S n i+3)*v n i := by
  obtain ⟨hp,hc⟩ := selected hi
  have hv := (step_spec hp).2.1.1
  have ht : ranked n i * (select n i).2 ≤ 4*n^2*(select n i).1 := by
    rw [← hc]
    exact Nat.div_mul_le_self ..
  have ht' : 4*n^2*(select n i).1 < (ranked n i+1)*(select n i).2 := by
    rw [← hc]
    exact (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self _)
  unfold S D u v
  rw [sub_add_cancel,show (ranked n i : ℤ)-2+3 = ranked n i + 1 by omega]
  exact ⟨by exact_mod_cast ht,by exact_mod_cast ht'.le⟩

theorem bounded (hi : i < (codes n).card) : 0 ≤ S n i ∧ S n i ≤ 8*D n := by
  obtain ⟨hu,hv,hs⟩ := components hi
  obtain ⟨h,h'⟩ := slope hi
  have hn : 1 ≤ (n : ℤ) := hu.1.trans hu.2
  have hd : 4*(n : ℤ) ≤ D n := by unfold D; nlinarith only [hn]
  have h₁ := le_mul_of_one_le_right (show 0 ≤ D n by omega) hu.1
  have h₂ := mul_le_mul_of_nonneg_left (hu.2.trans hs) (show 0 ≤ D n by omega)
  have hp : 0 < v n i := hv.1
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h',h₁,hv.2,hd,hn]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h,h₂,hp]

theorem spans (hj : j < (codes n).card) :
    (0 ≤ X n j ∧ X n j ≤ (j : ℤ)*n) ∧ (0 ≤ Y n j ∧ Y n j ≤ (j : ℤ)*n) := by
  have bound (f : ℕ → ℤ) (hf : ∀ k < j, 1 ≤ f k ∧ f k ≤ n) :
      0 ≤ ∑ k ∈ range j, f k ∧ ∑ k ∈ range j, f k ≤ (j : ℤ)*n := by
    constructor
    · exact sum_nonneg (fun k hk => (by decide : (0 : ℤ) ≤ 1).trans (hf k (mem_range.mp hk)).1)
    · have hh := sum_le_sum (s := range j) (fun k hk => (hf k (mem_range.mp hk)).2)
      simpa using hh
  exact ⟨bound (u n) (fun _ h => (components (h.trans hj)).1),
    bound (v n) (fun _ h => (components (h.trans hj)).2.1)⟩

theorem advance (a : ℕ) (i j : ℕ) :
    height n a i (j+1) = height n a i j - D n*u n j + S n i*v n j := by
  simp only [height,vector,X,Y,sum_range_succ]
  ring

theorem right_step (a : ℕ) (hj : j < (codes n).card) (h : i ≤ j) :
    (n : ℤ)*(2*((j : ℤ)-i)+1) ≤ 8*(height n a i j-height n a i (j+1)) := by
  have hd : S n i + 4*(j : ℤ) ≤ S n j + 4*(i : ℤ) := by
    unfold S; have := distance hj h; omega
  obtain ⟨_,hv,hs⟩ := components hj
  have hl : 2*((j : ℤ)-i)+1 ≤ S n j + 2 - S n i := by omega
  rw [advance]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*((j : ℤ)-i)+1 by omega),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ v n j from le_trans (by decide) hv.1),
    (slope hj).1]

theorem left_step (a : ℕ) (hi : i < (codes n).card) (h : j < i) :
    (n : ℤ)*(2*((i : ℤ)-j)-1) ≤ 8*(height n a i (j+1)-height n a i j) := by
  have hj := h.trans hi
  have hd : S n j + 4*(i : ℤ) ≤ S n i + 4*(j : ℤ) := by
    unfold S; have := distance hi h.le; omega
  obtain ⟨_,hv,hs⟩ := components hj
  have hl : 2*((i : ℤ)-j)-1 ≤ S n i - (S n j + 3) := by omega
  rw [advance]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*((i : ℤ)-j)-1 by omega),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ v n j from le_trans (by decide) hv.1),
    (slope hj).2]

theorem loss (a : ℕ) (hi : i < (codes n).card) (hj : j < (codes n).card) :
    (n : ℤ)*((i : ℤ)-j)^2 ≤ 8*(height n a i i-height n a i j) := by
  rcases le_total i j with h|h
  · induction j,h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h₁ := right_step a (show k < (codes n).card by omega) hk
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [h₁,ih (by omega)]
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ k hk ih =>
      have h₁ := left_step a hi hk
      have h₂ := ih (by omega)
      rw [Nat.cast_add,Nat.cast_one] at h₂
      linarith only [h₁,h₂]

end
end Unlayered.Chain
