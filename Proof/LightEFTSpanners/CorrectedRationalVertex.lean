import LightEFTSpanners.CorrectedPackingFront

/-! A bounded rational polytope has a vertex no more expensive
than any supplied feasible point. Maximize the number of tight
original inequalities under the given cost ceiling. The ceiling
is not counted in the maximization. -/
namespace LightEFTSpanners.RationalVertex
open Finset HalfSupport
variable {A I : Type*} [Fintype I]

def line (x y : A → ℚ) (t : ℚ) (a : A) := x a + t*(y a - x a)
def LinearOnLines (f : (A → ℚ) → ℚ) :=
  ∀ x y t, f (line x y t) = f x + t*(f y - f x)
def Satisfies (g : I → (A → ℚ) → ℚ) (x : A → ℚ) := ∀ i, 0 ≤ g i x
def restricted (g : I → (A → ℚ) → ℚ) (x : A → ℚ) :=
  univ.filter fun i => g i x = 0

variable {g : I → (A → ℚ) → ℚ} {c : (A → ℚ) → ℚ} {x y z : A → ℚ}

omit [Fintype I] in
theorem midpoint {f : (A → ℚ) → ℚ} (hf : LinearOnLines f)
    (hm : ∀ a, y a + z a = 2*x a) : f y + f z = 2*f x := by
  have hh : line y z (1/2) = x := by
    funext a
    unfold line
    linarith [hm a]
  have he := hf y z (1/2)
  rw [hh] at he
  linarith

theorem hit (hg : ∀ i, LinearOnLines (g i)) (hx : Satisfies g x)
    (he : ∀ i, g i x = 0 → g i y = 0) (hl : ∃ i, g i y < g i x) :
    ∃ t : ℚ, 0 < t ∧ Satisfies g (line x y t) ∧
      (restricted g x).card < (restricted g (line x y t)).card := by
  classical
  let L := univ.filter fun i => g i y < g i x
  let ratio := fun i => g i x / (g i x - g i y)
  obtain ⟨a,ha⟩ := hl
  obtain ⟨i,hi,hm⟩ := exists_min_image L ratio ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hd := (mem_filter.mp hi).2
  have hp : 0 < g i x := lt_of_le_of_ne (hx i) (by
    intro hh
    exact hd.ne ((he i hh.symm).trans hh))
  have hpos : 0 < ratio i := div_pos hp (sub_pos.mpr hd)
  refine ⟨ratio i,hpos,?_,?_⟩
  · intro j
    rw [hg]
    by_cases hj : g j y < g j x
    · have hh := (le_div_iff₀ (sub_pos.mpr hj)).mp
        (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
      linarith
    · exact add_nonneg (hx j) (mul_nonneg hpos.le (sub_nonneg.mpr (le_of_not_gt hj)))
  · apply card_lt_card
    refine ⟨?_,?_⟩
    · intro j hj
      have h := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [hg,h,he j h]; ring⟩
    · intro hh
      have heq : g i (line x y (ratio i)) = 0 := by
        rw [hg]
        have h := (div_mul_cancel₀ (g i x) (sub_pos.mpr hd).ne')
        change ratio i * (g i x - g i y) = g i x at h
        linarith
      exact hp.ne' (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,heq⟩))).2

theorem vertex (hg : ∀ i, LinearOnLines (g i)) (hc : LinearOnLines c)
    (hbox : ∀ x y, x ≠ y → ∃ i, g i y < g i x) (hx : Satisfies g x) :
    ∃ v, Satisfies g v ∧ c v ≤ c x ∧ Extreme (Satisfies g) v := by
  classical
  let pool := (univ : Finset I).powerset.filter fun T =>
    ∃ v, Satisfies g v ∧ c v ≤ c x ∧ T = restricted g v
  have hm (v) (hv : Satisfies g v) (hl : c v ≤ c x) : restricted g v ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),v,hv,hl,rfl⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image pool card ⟨_,hm x hx le_rfl⟩
  obtain ⟨v,hv,hl,rfl⟩ := (mem_filter.mp hT).2
  have unique (y) (hy : c y ≤ c v) (ht : ∀ i, g i v = 0 → g i y = 0) : v = y := by
    by_contra hne
    obtain ⟨t,hp,hs,hlt⟩ := hit hg hv ht (hbox _ _ hne)
    have hle : c (line v y t) ≤ c x := by
      rw [hc]
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hy))).trans hl
    exact not_lt_of_ge (hmax _ (hm _ hs hle)) hlt
  refine ⟨v,hv,hl,?_⟩
  intro y z hy hz he a
  have ht (i : I) (hi : g i v = 0) : g i y = 0 ∧ g i z = 0 := by
    have hh := midpoint (hg i) he
    constructor <;> linarith [hy i,hz i]
  by_cases hcy : c y ≤ c v
  · exact congrFun (unique _ hcy (fun i hi => (ht i hi).1)).symm a
  have hcz : c z ≤ c v := by linarith [midpoint hc he]
  have heq := congrFun (unique _ hcz (fun i hi => (ht i hi).2)) a
  linarith [he a]

end LightEFTSpanners.RationalVertex
