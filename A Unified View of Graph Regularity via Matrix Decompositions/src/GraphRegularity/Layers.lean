import GraphRegularity.Appendix
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Layers
open GraphRegularity.Appendix
variable {V : Type} [Fintype V]

def Piece (F : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  ∑ t ∈ F, if t ≤ x then w t else 0

theorem layers (F : Finset ℝ) (hp : ∀ a ∈ F, 0 < a) :
    ∃ w, (∀ t ∈ F, 0 < w t) ∧ ∀ x ∈ F, Piece F w x = x := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | insert a F ha ih =>
    obtain ⟨w,hw,he⟩ := ih (fun x hx => hp x (mem_insert_of_mem hx))
    have hn : a ∉ F := fun h => (ha a h).false
    have hl : ∑ x ∈ F, w x < a := by
      rcases F.eq_empty_or_nonempty with h|h
      · simpa [h] using hp a (mem_insert_self _ _)
      have hm := he _ (F.max'_mem h)
      have hu : Piece F w (F.max' h) = ∑ x ∈ F, w x :=
        sum_congr rfl fun x hx => ite_eq_left (le_max' F x hx)
      rw [← hu,hm]
      exact ha _ (F.max'_mem h)
    let u (x : ℝ) := if x = a then a - ∑ y ∈ F,w y else w x
    have hu (x : ℝ) (hx : x ∈ F) : u x = w x := ite_eq_right (ha x hx).ne
    refine ⟨u,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|h
      · simpa [u] using sub_pos.mpr hl
      · rw [hu _ h]
        exact hw t h
    · intro x hx
      rw [Piece,sum_insert hn]
      rcases mem_insert.mp hx with rfl|h
      · have hs : (∑ t ∈ F, if t ≤ x then u t else 0) = ∑ t ∈ F, w t :=
          sum_congr rfl fun t ht => (ite_eq_left (ha t ht).le).trans (hu t ht)
        simp [hs,u]
      · rw [ite_eq_right (not_le.mpr (ha x h)),zero_add]
        apply Eq.trans _ (he _ h)
        apply sum_congr rfl
        intro t ht
        rw [hu t ht]

def threshold (z : V → ℝ) (t : ℝ) := fun i => decide (t ≤ z i)

theorem integrate_vol (F : Finset ℝ) (w : ℝ → ℝ) (d z : V → ℝ)
    (he : ∀ i, Piece F w (z i) = z i) :
    ∑ t ∈ F, w t * vol d (threshold z t) = ∑ i, d i * z i := by
  simp only [vol,threshold,mul_sum,decide_eq_true_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv => rhs; rw [← he i,Piece,mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> ring

theorem integrate_rect (F : Finset ℝ) (w : ℝ → ℝ) (A : Mat V) (x y : V → ℝ)
    (hx : ∀ i, Piece F w (x i) = x i) (hy : ∀ j, Piece F w (y j) = y j) :
    ∑ t ∈ F, w t * rect A (threshold x t,threshold y t) =
      ∑ p, A p * min (x p.1) (y p.2) := by
  simp only [rect,threshold,mul_sum,inside,Bool.and_eq_true,decide_eq_true_eq,← le_min_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have he : Piece F w (min (x p.1) (y p.2)) = min (x p.1) (y p.2) := by
    rcases le_total (x p.1) (y p.2) with h|h
    · rw [min_eq_left h,hx]
    · rw [min_eq_right h,hy]
  conv => rhs; rw [← he,Piece,mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> ring

def levels (x y : V → ℝ) :=
  (univ.image x ∪ univ.image y).filter fun z => 0 < z

theorem layer_data (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    ∃ w, (∀ t ∈ levels x y, 0 < w t) ∧
      (∀ i, Piece (levels x y) w (x i) = x i) ∧
      (∀ j, Piece (levels x y) w (y j) = y j) := by
  have hp (a) (ha : a ∈ levels x y) : 0 < a := (mem_filter.mp ha).2
  obtain ⟨w,hw,he⟩ := layers _ hp
  have hz : Piece (levels x y) w 0 = 0 :=
    sum_eq_zero fun a ha => ite_eq_right (not_le.mpr (hp a ha))
  refine ⟨w,hw,fun i => ?_,fun j => ?_⟩
  · rcases (hx i).eq_or_lt with h|h
    · rw [← h]; exact hz
    · exact he _ (mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem x (mem_univ i)),h⟩)
  · rcases (hy j).eq_or_lt with h|h
    · rw [← h]; exact hz
    · exact he _ (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem y (mem_univ j)),h⟩)

end GraphRegularity.Layers
