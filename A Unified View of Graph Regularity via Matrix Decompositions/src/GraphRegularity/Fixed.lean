import GraphRegularity.LinearLP
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Layers
open GraphRegularity.Appendix
variable {V : Type} [Fintype V] {A : Mat V} {d : V → ℝ}
  {a b : ℝ} {CR CC : V → Prop} {U : Cut V}

theorem pinned_vol (S : V → Bool) (x : V → ℝ) (t u : ℝ) (ht : 0 < t) (hu : t ≤ u)
    (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 < d i → x i = if S i then u else 0) :
    vol d (threshold x t) = vol d S := by
  apply sum_congr rfl
  intro i _
  rcases (hd i).eq_or_lt with h|h
  · simp [← h]
  · cases hg : S i <;> simp [threshold,hx i h,hg,hu,not_le.mpr ht]

theorem exact_fixed (L : Form A d a b CR CC U)
    (cover : ∀ p, A p < 0 → CR p.1 ∨ CC p.2)
    (row : ∃ i, CR i ∧ 0 < d i ∧ U.1 i)
    (col : ∃ i, CC i ∧ 0 < d i ∧ U.2 i)
    (pins : ∀ i, 0 < d i → CR i ∧ CC i)
    (hd : ∀ i, 0 ≤ d i) (ha : 0 < a) (hb : 0 < b)
    (hua : vol d U.1 = a) (hub : vol d U.2 = b)
    (optimal : ∀ L' : Form A d a b CR CC U, objective A L'.z ≤ objective A L.z) :
    ∃ t ∈ levels L.x L.y, let C := (threshold L.x t,threshold L.y t)
      vol d C.1 = a ∧ vol d C.2 = b ∧ ratio A d U ≤ ratio A d C := by
  obtain ⟨L',he⟩ := linear_witness A d U ha hb hua hub CR CC
  have hl : rect A U ≤ 2*a*b * objective A L.z :=
    he.ge.trans (mul_le_mul_of_nonneg_left (optimal L') (by positivity))
  obtain ⟨t,ht,hh⟩ := rounding (L.unpack cover row col) hd
  let C : Cut V := (threshold L.x t,threshold L.y t)
  change 0 < vol d C.1 ∧ 0 < vol d C.2 ∧ objective A L.z * den d a b C ≤ rect A C at hh
  change t ∈ levels L.x L.y at ht
  have ht0 := (mem_filter.mp ht).2
  have ht1 : t ≤ L.t := by
    rcases mem_union.mp (mem_filter.mp ht).1 with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (L.hx i).2
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (L.hy i).2
  have h1 : vol d C.1 = a :=
    (pinned_vol U.1 L.x t L.t ht0 ht1 hd (fun i h => L.rows i (pins i h).1)).trans hua
  have h2 : vol d C.2 = b :=
    (pinned_vol U.2 L.y t L.t ht0 ht1 hd (fun i h => L.cols i (pins i h).2)).trans hub
  refine ⟨t,ht,h1,h2,?_⟩
  change ratio A d U ≤ ratio A d C
  rw [ratio,ratio,hua,hub,h1,h2]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h3 := hh.2.2
  rw [den,h1,h2] at h3
  linarith only [hl,h3]

def single (i : V) := fun j => decide (j = i)

theorem pinned_or_positive (A : Mat V) (d : V → ℝ)
    (cover : ∀ p, A p < 0 → CR p.1 ∨ CC p.2) :
    (∀ i, 0 < d i → CR i ∨ CC i) ∨
      ∃ C, 0 < vol d C.1 ∧ 0 < vol d C.2 ∧ 0 ≤ rect A C := by
  by_cases h : ∀ i, 0 < d i → CR i ∨ CC i
  · exact .inl h
  push Not at h
  obtain ⟨i,hi,hr,hc⟩ := h
  have hn : 0 ≤ A (i,i) := le_of_not_gt fun hp =>
    (cover (i,i) hp).elim hr hc
  refine .inr ⟨(single i,single i),?_,?_,?_⟩
  · simpa [vol,single] using hi
  · simpa [vol,single] using hi
  · simpa [rect,inside,single,Fintype.sum_prod_type,ite_and] using hn

end GraphRegularity.Layers
