import Unlayered.Chords
import Unlayered.Normals

namespace Unlayered.Annulus
open Outer Finset Base
noncomputable section
variable {t : ℝ} {p q : Point} {W : Finset Point}

structure Shell (t : ℝ) (W : Finset Point) : Prop where
  large : 1000 ≤ t
  count : t^2 ≤ 63000000000000*(W.card : ℝ)
  fits : ∀ p ∈ W, Suitable t p
  separated : ∀ p ∈ W, ∀ q ∈ W, p ≠ q → 24/t^2 ≤ |slope p - slope q|

theorem shell (ht : 1000 ≤ t) : ∃ W : Finset Point, Shell t W := by
  obtain ⟨S,hc,hn,hs⟩ := group ht
  choose! p hp using fun i hi => exists_band ht (hn i hi)
  have h (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hne : i ≠ j) :
      24/t^2 ≤ |slope (p i) - slope (p j)| := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact (gap ht (hn i hi) (hn j hj) (hp i hi) (hp j hj) (hs i hi j hj hl)).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (gap ht (hn j hj) (hn i hi) (hp j hj) (hp i hi) (hs j hj i hi hl)).trans (le_abs_self _)
  have hinj : Set.InjOn p S := by
    intro i hi j hj he
    by_contra hne
    have hh := h i hi j hj hne
    rw [he,sub_self,abs_zero] at hh
    have ht' : 0 < t := by linarith
    exact (not_lt_of_ge hh) (by positivity)
  refine ⟨S.image p,ht,by rwa [card_image_of_injOn hinj],?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact suitable ht (hn i hi) (hp i hi)
  · intro x hx y hy hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact h i hi j hj (fun h => hne (congrArg p h))

theorem Shell.upper (h : Shell t W) : (W.card : ℝ) ≤ t^2 := by
  have ht : 0 < t := by linarith [h.large]
  have hb : 2 ≤ t^2 := by linarith [pow_le_pow_left₀ (by norm_num) h.large 2]
  rcases sector W slope h.separated (by norm_num : (0 : ℝ) ≤ 1)
      (fun p hp => (h.fits p hp).slope_range) with hu|hu
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
    linarith
  · rw [hu,card_empty,Nat.cast_zero];positivity

theorem Shell.strict (h : Shell t W) (hp : p ∈ W) (hq : q ∈ W) (hne : p ≠ q) :
    Outer.dot q p < Outer.sq q :=
  chord (spread h.large (h.fits p hp) (h.fits q hq))
    (gap_chord h.large (h.fits p hp) (h.fits q hq) (h.separated p hp q hq hne))

theorem Shell.support (h : Shell t W) (hp : p ∈ W) : Exposes (W : Set Point) p p.1 p.2 :=
  exposed (D := ⌊2*t^2⌋)
    (fun v hv => ⟨(h.fits v hv).bend.1,(h.fits v hv).bend.2.1⟩)
    (fun u hu v hv => spread h.large (h.fits u hu) (h.fits v hv))
    (fun u hu v hv hne => gap_chord h.large (h.fits u hu) (h.fits v hv)
      (h.separated u hu v hv hne)) hp

theorem Shell.strong (h : Shell t W) : Strong (W : Set Point) :=
  strong_of_exposed (fun _ hp => ⟨_,_,h.support hp⟩)

/-- Lemma 20 for every radius t³ with t at least 1000, with constants.
The signed convention is repaired by retaining a single octant. -/
theorem lemma20 (ht : 1000 ≤ t) :
    ∃ W : Finset Point, Strong (W : Set Point) ∧
      t^2 ≤ 63000000000000*(W.card : ℝ) ∧ (W.card : ℝ) ≤ t^2 ∧
      ∀ p ∈ W, t^3-1/t ≤ length p ∧ length p ≤ t^3 := by
  obtain ⟨W,h⟩ := shell ht
  exact ⟨W,h.strong,h.count,h.upper,fun p hp => ⟨(h.fits p hp).inner,(h.fits p hp).outer⟩⟩

end
end Unlayered.Annulus
