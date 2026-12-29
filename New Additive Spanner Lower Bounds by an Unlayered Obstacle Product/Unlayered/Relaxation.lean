import Unlayered.Ports
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Appendix B. A single equality and a homogeneous objective allow an even
sparser optimal solution. We exhibit it rather than assume attainment. -/

namespace Unlayered.LP
open Finset Inner

variable {ι : Type*}
noncomputable def dot (S : Finset ι) (w f : ι → ℝ) := ∑ j ∈ S, w j * f j

def Feasible (S : Finset ι) (x : ι → ℝ) (b : ℝ) (w : ι → ℝ) :=
  (∀ j ∈ S, 0 ≤ w j) ∧ dot S w x = b

def Opt (S : Finset ι) (x y : ι → ℝ) (b : ℝ) (w : ι → ℝ) :=
  Feasible S x b w ∧ ∀ v, Feasible S x b v → dot S v y ≤ dot S w y

theorem dual {S : Finset ι} {x y w : ι → ℝ} {b m : ℝ}
    (hw : Feasible S x b w) (hm : ∀ j ∈ S, y j ≤ m * x j) :
    dot S w y ≤ m*b := by
  rw [← hw.2]
  unfold dot
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  calc
    _ ≤ w j * (m * x j) := mul_le_mul_of_nonneg_left (hm j hj) (hw.1 j hj)
    _ = _ := by ring

theorem positive {S : Finset ι} {x y : ι → ℝ} {b m : ℝ}
    (hb : 0 < b) (hf : ∃ w, Feasible S x b w)
    (hm : ∀ j ∈ S, y j ≤ m * x j) :
    ∃ w, Opt S x y b w ∧ ∃ a, ∀ j, w j ≠ 0 → j = a := by
  classical
  have hn : (S.filter fun j => 0 < x j).Nonempty := by
    obtain ⟨w,hw⟩ := hf
    by_contra h
    have he : dot S w x ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      exact mul_nonpos_of_nonneg_of_nonpos (hw.1 j hj)
        (le_of_not_gt fun hx => h ⟨j, mem_filter.mpr ⟨hj,hx⟩⟩)
    exact hb.not_ge (hw.2 ▸ he)
  obtain ⟨a,ha,hmax⟩ := exists_max_image _ (fun j => y j / x j) hn
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  have hma : y a / x a ≤ m := (div_le_iff₀ hx).mpr (hm a ha)
  let w : ι → ℝ := fun j => if a = j then b / x a else 0
  have val (f : ι → ℝ) : dot S w f = b / x a * f a := by
    simp [dot, w, ite_mul, ha]
  refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, a, ?_⟩
  · intro j _
    unfold w
    split <;> positivity
  · rw [val, div_mul_cancel₀ _ hx.ne']
  · intro v hv
    rw [val, show b / x a * y a = y a / x a * b by ring]
    apply dual hv
    intro j hj
    rcases lt_or_ge 0 (x j) with h|h
    · exact (div_le_iff₀ h).mp (hmax _ (mem_filter.mpr ⟨hj,h⟩))
    · exact (hm j hj).trans (mul_le_mul_of_nonpos_right hma h)
  · intro j hj
    by_contra h
    exact hj (ite_eq_right (Ne.symm h))

theorem sparse {S : Finset ι} {x y : ι → ℝ} {b m : ℝ}
    (hf : ∃ w, Feasible S x b w) (hm : ∀ j ∈ S, y j ≤ m * x j) :
    ∃ w, Opt S x y b w ∧ ∀ j k, w j ≠ 0 → w k ≠ 0 → j = k := by
  rcases lt_trichotomy 0 b with h|h|h
  · obtain ⟨w,hw,a,ha⟩ := positive h hf hm
    exact ⟨w,hw, fun j k hj hk => (ha j hj).trans (ha k hk).symm⟩
  · subst b
    refine ⟨fun _ => 0, ⟨⟨by simp, by simp [dot]⟩, ?_⟩, by simp⟩
    intro v hv
    simpa [dot] using dual hv hm
  · have flip (w : ι → ℝ) : Feasible S (fun j => -x j) (-b) w ↔ Feasible S x b w := by
      simp [Feasible, dot, Finset.sum_neg_distrib]
    have hf' : ∃ w, Feasible S (fun j => -x j) (-b) w :=
      hf.imp fun w hw => (flip w).mpr hw
    have hm' : ∀ j ∈ S, y j ≤ -m * -x j := by simpa using hm
    obtain ⟨w,hw,a,ha⟩ := positive (neg_pos.mpr h) hf' hm'
    exact ⟨w, ⟨(flip w).mp hw.1, fun v hv => hw.2 v ((flip v).mpr hv)⟩,
      fun j k hj hk => (ha j hj).trans (ha k hk).symm⟩

/-- Propositions 12, 17 and 18. The index type may distinguish Q₁ and Q₂.
The constraints are exactly the two signed, translated generator families. -/
theorem lp1 {r c i : ℤ} (hr : 2*c ≤ r) (hi : Valid c i)
    {S : Finset ι} {x y : ι → ℤ} {b : ℝ}
    (hq : ∀ j ∈ S, Step r c (x j + X r c i) (y j + Y c i))
    (hf : ∃ w, Feasible S (fun j => (x j : ℝ)) b w) :
    ∃ w, Opt S (fun j => (x j : ℝ)) (fun j => (y j : ℝ)) b w ∧
      ∀ j k, w j ≠ 0 → w k ≠ 0 → j = k := by
  apply sparse (m := -(i : ℝ)) hf
  intro j hj
  have h := (support hr hi (hq j hj)).1
  simp only [add_sub_cancel_right] at h
  exact_mod_cast h

/-- Proposition 16. Mass to move onto the right and left neighbors.
For the application to Q₁ and availability at endpoints see neighborTransfer. -/
theorem compress {S : Finset ι} {x y w : ι → ℝ} {i : ℝ}
    (hw : ∀ j ∈ S, 0 ≤ w j)
    (h₁ : ∀ j ∈ S, y j ≤ -i * x j)
    (h₂ : ∀ j ∈ S, y j ≤ -(i-1) * x j) :
    let R := dot S w (fun j => max (x j) 0)
    let L := dot S w (fun j => max (-x j) 0)
    0 ≤ R ∧ 0 ≤ L ∧ dot S w x = R-L ∧ dot S w y ≤ -i*R+(i-1)*L := by
  dsimp only [dot]
  refine ⟨sum_nonneg fun j hj => mul_nonneg (hw j hj) (le_max_right ..),
    sum_nonneg fun j hj => mul_nonneg (hw j hj) (le_max_right ..), ?_, ?_⟩
  · rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rcases le_total 0 (x j) with h|h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    rcases le_total 0 (x j) with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left (h₁ j hj) (hw j hj)]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left (h₂ j hj) (hw j hj)]

end Unlayered.LP
