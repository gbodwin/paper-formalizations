import Bands22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V] {u : U → ℝ} {v : V → ℝ}

theorem subset_area (hu : Prob u) (hv : Prob v) {D E : Region U V}
    (h : ∀ p, D p → E p) : area u v D ≤ area u v E := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases he : D (x,y)
  · simp [he,h _ he]
  · simp only [he,ite_false]
    split
    · exact mul_nonneg (hu.1 x) (hv.1 y)
    · exact le_rfl

theorem vol_area (b : Box U V) : vol u v b = |b.c| * area u v b.hit := by
  simp only [vol,area,Box.atP,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : b.hit (x,y) <;> simp [h,mul_comm]

theorem area_nn (hu : Prob u) (hv : Prob v) (D : Region U V) : 0 ≤ area u v D := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split
  · exact mul_nonneg (hu.1 x) (hv.1 y)
  · exact le_rfl

theorem tail (hu : Prob u) (hv : Prob v) {r : ℕ}
    (A : I → Box U V) (hi : Fintype.card I ≤ r)
    (hA : ∀ i, |(A i).c| *√(area u v (A i).hit) ≤ 4^r)
    {D : Region U V} {k : ℕ} (ht : Tiles D k) (hs : (4:ℝ)^r * √(area u v D) ≤ 1) :
    Bound u v (part D (value A)) ((k:ℝ)*r) := by
  induction ht with
  | single P Q =>
    let F := fun i => clip (A i) P Q
    refine ⟨I,inferInstance,F,?_,?_,?_⟩
    · simpa using (show (Fintype.card I:ℝ) ≤ r by exact_mod_cast hi)
    · funext p
      simp only [value,F,clip_eval,part]
      by_cases h : P p.1 ∧ Q p.2 <;> simp [h]
    intro i
    have h1 : area u v (F i).hit ≤ area u v (A i).hit :=
      subset_area hu hv fun _ h => ⟨h.1.1,h.2.1⟩
    have h2 : area u v (F i).hit ≤ area u v (fun p => P p.1 ∧ Q p.2) :=
      subset_area hu hv fun _ h => ⟨h.1.2,h.2.2⟩
    rw [vol_area,← sq_sqrt (area_nn hu hv (F i).hit),pow_two,← mul_assoc]
    exact (mul_le_mul ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt h1) (abs_nonneg _)).trans
      (hA i)) (sqrt_le_sqrt h2) (sqrt_nonneg _) (by positivity)).trans hs
  | @plus D E k l _ _ sep ih ig =>
    have h (T : Region U V) (he : ∀ p, T p → D p ∨ E p) :=
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (subset_area hu hv he))
        (show 0 ≤ (4:ℝ)^r by positivity)).trans hs
    have eq : part (fun p => D p ∨ E p) (value A) = fun p =>
        part D (value A) p + part E (value A) p := by
      funext p
      by_cases e : D p
      · simp [part,e,show ¬E p from sep p e]
      · simp [part,e]
    rw [eq,Nat.cast_add,add_mul]
    exact (ih (h D (fun _ e => .inl e))).add (ig (h E (fun _ e => .inr e)))

theorem short_tail (hu : Prob u) (hv : Prob v) (hp : ∀ y, 0 < v y)
    {r : ℕ} (hr : 0 < r) (A : I → Box U V) (hi : Fintype.card I ≤ r)
    (hd : depthTwo A) (he : energy u v (value A) ≤ 1)
    (hA : ∀ i, |(A i).c| *√(area u v (A i).hit) ≤ 4^r)
    (J : ℕ) (hj : 7*(r:ℝ)+2 ≤ (4/3:ℝ)^J) :
    Bound u v (value A) (3*r+66*r*(J+1)) := by
  obtain ⟨D,ht,hD,hb,_⟩ := bands hu hv hp hr A hi hd he J
  have h1 : 3*((4:ℝ)^r)^2 ≤ amp (J+1) := by
    calc
      _ ≤ 4*((4:ℝ)^r)^2 := by exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = (2:ℝ)^(↑(4*r+2:ℕ):ℝ) := by
        rw [rpow_natCast,pow_add,pow_mul]
        rw [show (2:ℝ)^4 = 4^2 by norm_num,← pow_mul,Nat.mul_comm r 2,pow_mul]
        ring
      _ ≤ _ := by
        unfold amp
        apply rpow_le_rpow_of_exponent_le (by norm_num)
        rw [pow_succ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) r]
  have hs : (4:ℝ)^r*√(area u v D) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt (area_nn hu hv D)]
    linarith [mul_le_mul_of_nonneg_right h1 (area_nn hu hv D)]
  have k := (tail hu hv A hi hA ht hs).add hb
  have eq : (fun p => part D (value A) p + part (fun p => ¬ D p) (value A) p) =
      value A := by
    funext p
    by_cases h : D p <;> simp [part,h]
  rw [eq] at k
  simpa using k
end Wrap
