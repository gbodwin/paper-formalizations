import PublicGoods.Approx
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Grid
open Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {a x y b : Vec ι} {ε δ : ℝ}

/-- With a tolerance ε, protect the contracted actions (1-δ)b.
The utility comparisons continue to use the original target. -/
def Guard (E : Economy ι) (a : Vec ι) (ε δ : ℝ) (x : Vec ι) :=
  ∀ (C : Set ι) (b : Vec ι), C.Nonempty → b ∈ Box → Supported C b →
    (∀ i ∈ C, E.u a i + ε < E.u b i) →
      (1-δ) • b ≤ x ∧ ∀ i ∈ C, 0 < x i

/-- A grid cell meeting the contracted witness in the chosen coordinate. -/
theorem crossing (E : Economy ι) (hb : b ∈ Box) (hx : x ∈ Box) (i : ι)
    (hd : 0 < δ) (hu : δ ≤ 1) (hl : (1-δ) • b ≤ x)
    (hr : x i ≤ ((1-δ) • b) i + δ) : E.u b i ≤ E.u x i + δ := by
  classical
  let z : Vec ι := fun j => if j = i then (x i - ((1-δ) • b) i)/δ else 0
  have hz : z ∈ Box := by
    constructor <;> intro j <;> by_cases hj : j = i
    · simpa [z,hj] using div_nonneg (sub_nonneg.mpr (hl i)) hd.le
    · simp [z,hj]
    · simpa [z,hj] using (div_le_one hd).mpr (show x i - ((1-δ) • b) i ≤ δ by linarith)
    simp [z,hj]
  let w := (1-δ) • b + δ • z
  have he : w i = x i := by
    change ((1-δ) • b) i + δ * ((fun j => if j = i then (x i - ((1-δ) • b) i)/δ else 0) i) = _
    simp only [↓reduceIte,mul_div_cancel₀ _ hd.ne']
    ring
  have hle : w ≤ x := by
    intro j
    by_cases hj : j = i
    · exact hj.symm ▸ he.le
    simpa [w,z,hj] using hl j
  have hw : w ∈ Box := (convex_Icc _ _) hb hz (sub_nonneg.mpr hu) hd.le (sub_add_cancel _ _)
  have hc : (1-δ)*E.u b i + δ*E.u z i ≤ E.u w i :=
    (E.conc i).2 hb hz (sub_nonneg.mpr hu) hd.le (sub_add_cancel _ _)
  have hb' : E.u b i ≤ 1 := (E.range hb).2 i
  have hz' : 0 ≤ E.u z i := (E.range hz).1 i
  linarith [E.own_mono hw hx hle i he,mul_le_mul_of_nonneg_left hb' hd.le,
    mul_nonneg hd.le hz']

theorem update (hx : x ∈ Box) (hy : y ∈ Box) (h : Guard E a ε δ x) (i : ι)
    (hd : 0 < δ) (hu : δ ≤ 1) (hs : x i - y i ≤ δ)
    (he : ∀ j, j ≠ i → y j = x j)
    (hc : E.u x i ≤ E.u a i + (ε - δ)) : Guard E a ε δ y := by
  intro C b hn hb hb' hg
  obtain ⟨hle,hp⟩ := h C b hn hb hb' hg
  have hi (hi : i ∈ C) : ((1-δ) • b) i < y i := by
    by_contra! hneg
    have hh := crossing E hb hx i hd hu hle (by linarith)
    linarith [hg i hi]
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      by_cases hh : i ∈ C
      · exact (hi hh).le
      simpa [hb' i hh] using hy.1 i
    rw [he j hj];exact hle j
  intro j hj
  by_cases hji : j = i
  · subst j
    exact (mul_nonneg (sub_nonneg.mpr hu) (hb.1 i)).trans_lt (hi hj)
  rw [he j hji];exact hp j hj

theorem initial (E : Economy ι) (a : Vec ι) (ε : ℝ) (hd : 0 < δ) :
    Guard E a ε δ 1 := by
  intro _ b _ hb _ _
  refine ⟨fun i => ?_,fun _ _ => zero_lt_one⟩
  change (1-δ) * b i ≤ 1
  linarith [show b i ≤ 1 from hb.2 i,mul_nonneg hd.le (show 0 ≤ b i from hb.1 i)]
end PublicGoods.Grid
