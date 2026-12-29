import Unlayered.Angles
namespace Unlayered.Annulus
open Outer Finset Base
open scoped Classical
noncomputable section
variable {t : ℝ} {W : Finset Point}

/-- The closed sector can cross the zero angle. -/
def circular (W : Finset Point) (a ψ : ℝ) :=
  W.filter fun p => ∃ k : ℤ, a ≤ angle p + 2*Real.pi*k ∧ angle p + 2*Real.pi*k ≤ a+ψ

theorem Shell.circular_count (h : Shell t W) (a ψ : ℝ) (hψ : 0 ≤ ψ) :
    ((circular W a ψ).card : ℝ) ≤ 1+ψ*t^2/6 := by
  suffices ∃ b, circular W a ψ ⊆ sectorPoints W b ψ by
    obtain ⟨b,hb⟩ := this
    exact (Nat.cast_le.mpr (card_le_card hb)).trans (h.sector_count b ψ hψ)
  by_cases hs : Real.pi/4 ≤ ψ
  · refine ⟨0,?_⟩
    intro p hp
    have hw := (mem_filter.mp hp).1
    obtain ⟨hl,hu⟩ := (h.fits p hw).angle_range
    exact mem_filter.mpr ⟨hw,hl,by linarith⟩
  rcases (circular W a ψ).eq_empty_or_nonempty with he|⟨p,hp⟩
  · exact ⟨0,by rw [he]; exact empty_subset _⟩
  obtain ⟨hw,k,hk,hk'⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := (h.fits p hw).angle_range
  refine ⟨a - 2*Real.pi*k,?_⟩
  intro q hq
  obtain ⟨hv,j,hj,hj'⟩ := mem_filter.mp hq
  obtain ⟨hl',hu'⟩ := (h.fits q hv).angle_range
  have ht : 0 < 2*Real.pi := by positivity
  have he : j = k := by
    rcases lt_trichotomy j k with hlt|he|hgt
    · have hh : (j : ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
      linarith only [mul_le_mul_of_nonneg_left hh ht.le,hj,hk',hl,hu',hs,ht]
    · exact he
    · have hh : (k : ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
      linarith only [mul_le_mul_of_nonneg_left hh ht.le,hk,hj',hl',hu,hs,ht]
  subst j
  exact mem_filter.mpr ⟨hv,by linarith,by linarith⟩

theorem cube_root (r : ℝ) (hr : 0 ≤ r) : ∃ t : ℝ, 0 ≤ t ∧ t^3 = r := by
  have ht : 0 ≤ r+1 := by linarith
  have hf : Continuous fun x : ℝ => x^3 := continuous_id.pow 3
  have hb : r ≤ (r+1)^3 := by
    linarith [sq_nonneg r,pow_nonneg hr 3]
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc ht hf.continuousOn
    (show r ∈ Set.Icc ((0:ℝ)^3) ((r+1)^3) from ⟨by simpa,hb⟩)
  exact ⟨t,ht'.1,he⟩

/-- The size bounds are asymptotic. For small radii the empty set suffices. -/
theorem lemma20_all (r : ℝ) (hr : 0 ≤ r) :
    ∃ (t : ℝ) (W : Finset Point), 0 ≤ t ∧ t^3 = r ∧ Strong (W : Set Point) ∧
      (1000 ≤ t → t^2 ≤ 63000000000000*(W.card : ℝ)) ∧ (W.card : ℝ) ≤ t^2 ∧
      ∀ p ∈ W, r-1/t ≤ length p ∧ length p ≤ r := by
  obtain ⟨t,ht,rfl⟩ := cube_root r hr
  by_cases hl : 1000 ≤ t
  · obtain ⟨W,hw,hc,hu,hh⟩ := lemma20 hl
    exact ⟨t,W,ht,rfl,hw,fun _ => hc,hu,hh⟩
  exact ⟨t,∅,ht,rfl,by simp [Strong],fun h => (hl h).elim,by simp [sq_nonneg],by simp⟩

theorem lemma7_circular (r : ℝ) (hr : 1000^3 ≤ r) :
    ∃ (t : ℝ) (W : Finset Point), 1000 ≤ t ∧ t^3 = r ∧ Strong (W : Set Point) ∧
      t^2 ≤ 63000000000000*(W.card : ℝ) ∧ (W.card : ℝ) ≤ t^2 ∧
      (∀ p ∈ W, r-1/t ≤ length p ∧ length p ≤ r) ∧
      (∀ a ψ : ℝ, 0 ≤ ψ → ((circular W a ψ).card : ℝ) ≤ 1+ψ*t^2/6) ∧
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → Outer.dot q p < Outer.sq q := by
  obtain ⟨t,ht,rfl⟩ := cube_root r ((by norm_num : (0:ℝ) ≤ 1000^3).trans hr)
  have hl : 1000 ≤ t := by
    by_contra! h
    exact (not_lt_of_ge hr) (pow_lt_pow_left₀ h ht (by decide))
  obtain ⟨W,h⟩ := shell hl
  exact ⟨t,W,hl,rfl,h.strong,h.count,h.upper,fun p hp => ⟨(h.fits p hp).inner,(h.fits p hp).outer⟩,
    h.circular_count,fun _ hp _ hq => h.strict hp hq⟩
end
end Unlayered.Annulus
