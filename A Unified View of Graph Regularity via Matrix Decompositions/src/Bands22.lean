import Shell22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V] {u : U → ℝ} {v : V → ℝ}

theorem total_area (hu : Prob u) (hv : Prob v) (D : Region U V) : area u v D ≤ 1 := by
  calc
    _ ≤ ∑ x, ∑ y, u x*v y := sum_le_sum fun x _ => sum_le_sum fun y _ => by
      split
      · exact le_rfl
      · exact mul_nonneg (hu.1 x) (hv.1 y)
    _ = _ := by simp only [← mul_sum,hv.2,mul_one,hu.2]

theorem bands (hu : Prob u) (hv : Prob v) (hp : ∀ y, 0 < v y)
    {r : ℕ} (hr : 0 < r) (A : I → Box U V) (hi : Fintype.card I ≤ r)
    (hd : depthTwo A) (he : energy u v (value A) ≤ 1) (J : ℕ) :
    ∃ D : Region U V, Tiles D 3 ∧ amp (J+1)*area u v D ≤ 3 ∧
      Bound u v (part (fun p => ¬ D p) (value A)) (66*r*(J+1)) ∧
      ((∀ p, |value A p| < √r*amp J) → Bound u v (value A) (66*r*(J+1))) := by
  obtain ⟨a,b,ha,hb,ea,eb,hx⟩ := leverage hp hr A hi he
  let H := high a b
  have hsr : (0:ℝ) < √r := by positivity
  have piece (j : ℕ) (D : Region U V) (k : ℕ) (hk : k ≤ 6)
      (ht : Tiles D k) (hs : amp j*area u v D ≤ 3)
      (he' : ∀ p, D p → |value A p| < √r*amp j) :
      Bound u v (part D (value A)) (66*r) := by
    apply (onTiles hu hv hr A hi hd ht (mul_pos hsr (pos j)) he').mono
    rw [show 18*√r*(√r*amp j)*area u v D = 18*√r^2*(amp j*area u v D) by ring,
      sq_sqrt (by positivity)]
    have hk' : (k:ℝ) ≤ 6 := by exact_mod_cast hk
    have hn : (0:ℝ) ≤ r := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hk' hn,mul_le_mul_of_nonneg_right hs hn]
  have hs0 (D : Region U V) : amp 0*area u v D ≤ 3 := by
    have hh : amp 0 = 2 := by simp [amp]
    rw [hh]
    linarith [total_area hu hv D]
  have tiny (j : ℕ) (D : Region U V) (h : ∀ p, D p → H j p) :=
    small_area hu hv ha hb ea eb j h
  have low (j : ℕ) (p) (h : ¬H j p) := low_entry ha hr hx j p h
  have add (j : ℕ) (E : Region U V)
      (h : Bound u v (part (fun p => ¬H j p) (value A)) (66*r*(j+1)))
      (k : Bound u v (part E (value A)) (66*r)) :
      Bound u v (fun p => part (fun p => ¬H j p) (value A) p + part E (value A) p)
        (66*r*((j+1:ℕ)+1)) := by
    apply (h.add k).mono
    push_cast
    exact le_of_eq (by ring)
  have first (j : ℕ) : Bound u v (part (fun p => ¬H j p) (value A)) (66*r*(j+1)) := by
    induction j with
    | zero =>
      simpa using piece 0 _ 2 (by decide) (low_tiles a b 0) (hs0 _) (low 0)
    | succ j ih =>
      let D := fun p => H j p ∧ ¬H (j+1) p
      have e : Tiles D 6 := (high_tiles a b j).meet (low_tiles a b (j+1))
      have k := piece (j+1) D 6 le_rfl e (tiny j D (fun _ h => h.1))
        (fun p h => low (j+1) p h.2)
      have eq : part (fun p => ¬H (j+1) p) (value A) = fun p =>
          part (fun p => ¬H j p) (value A) p + part D (value A) p := by
        funext p
        by_cases h : H j p
        · simp [part,D,h]
        · have hn : ¬H (j+1) p := fun hh => h (nested a b j p hh)
          simp [part,D,h,hn]
      rw [eq]
      exact add j D ih k
  refine ⟨H J,high_tiles a b J,tiny J _ (fun _ h => h),first J,?_⟩
  intro hx'
  cases J with
  | zero =>
    have et : Tiles (fun _ : U × V => True) 1 :=
      (Tiles.single (fun _ => True) (fun _ => True)).change (by simp)
    have g := piece 0 _ 1 (by decide) et (hs0 _) (fun p _ => hx' p)
    have eq : part (fun _ => True) (value A) = value A := by funext p; simp [part]
    rw [eq] at g
    simpa using g
  | succ j =>
    have g := piece (j+1) (H j) 3 (by decide) (high_tiles a b j)
      (tiny j _ (fun _ h => h)) (fun p _ => hx' p)
    have k := add j (H j) (first j) g
    have eq : (fun p => part (fun p => ¬H j p) (value A) p + part (H j) (value A) p)
        = value A := by
      funext p
      by_cases h : H j p <;> simp [part,h]
    rwa [eq] at k
end Wrap
