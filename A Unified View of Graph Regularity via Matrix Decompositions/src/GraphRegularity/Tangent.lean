import GraphRegularity.Layers
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Layers
open GraphRegularity.Appendix
variable {V : Type} [Fintype V]

-- t is the common upper bound. A negative entry has at least one endpoint pinned to 0 or t.
structure LP (A : Mat V) (d : V → ℝ) (a b : ℝ) where
  t : ℝ
  x : V → ℝ
  y : V → ℝ
  z : Mat V
  hx : ∀ i, 0 ≤ x i ∧ x i ≤ t
  hy : ∀ i, 0 ≤ y i ∧ y i ≤ t
  norm : b * (∑ i, d i * x i) + a * (∑ i, d i * y i) = 1
  upper : ∀ p, z p ≤ x p.1 ∧ z p ≤ y p.2
  tight : ∀ p, A p < 0 → z p = min (x p.1) (y p.2)
  row : ∃ i, 0 < d i ∧ x i = t
  col : ∃ i, 0 < d i ∧ y i = t

def objective (A Z : Mat V) := ∑ p, A p * Z p
def den (d : V → ℝ) (a b : ℝ) (C : Cut V) := b * vol d C.1 + a * vol d C.2
def ratio (A : Mat V) (d : V → ℝ) (C : Cut V) :=
  rect A C / Real.sqrt (vol d C.1 * vol d C.2)

variable {A : Mat V} {d : V → ℝ} {a b : ℝ}

theorem integrate_den (F : Finset ℝ) (w : ℝ → ℝ) (L : LP A d a b)
    (hx : ∀ i, Piece F w (L.x i) = L.x i) (hy : ∀ j, Piece F w (L.y j) = L.y j) :
    ∑ t ∈ F, w t * den d a b (threshold L.x t,threshold L.y t) = 1 := by
  simp only [den,mul_add,mul_left_comm (w _),sum_add_distrib,← mul_sum]
  rw [integrate_vol F w d L.x hx,integrate_vol F w d L.y hy,L.norm]

theorem gain (L : LP A d a b) :
    objective A L.z ≤ ∑ p, A p * min (L.x p.1) (L.y p.2) := by
  apply sum_le_sum
  intro p _
  rcases lt_or_ge (A p) 0 with h|h
  · exact le_of_eq (by rw [L.tight p h])
  · exact mul_le_mul_of_nonneg_left (le_min (L.upper p).1 (L.upper p).2) h

theorem positive (d z : V → ℝ) (hd : ∀ i, 0 ≤ d i)
    {t u : ℝ} (ht : t ≤ u) (h : ∃ i, 0 < d i ∧ z i = u) :
    0 < vol d (threshold z t) := by
  obtain ⟨i,hi,he⟩ := h
  apply sum_pos'
  · intro j _
    split <;> simp [hd]
  · exact ⟨i,mem_univ _,by simp [threshold,he,ht,hi]⟩

theorem rounding (L : LP A d a b) (hd : ∀ i, 0 ≤ d i) :
    ∃ t ∈ levels L.x L.y, let C := (threshold L.x t,threshold L.y t)
      0 < vol d C.1 ∧ 0 < vol d C.2 ∧ objective A L.z * den d a b C ≤ rect A C := by
  obtain ⟨w,hw,hx,hy⟩ := layer_data L.x L.y (fun i => (L.hx i).1) (fun j => (L.hy j).1)
  let F := levels L.x L.y
  let C (t : ℝ) := (threshold L.x t, threshold L.y t)
  have hd' := integrate_den F w L hx hy
  have hn : F.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hd'
  have hh : ∃ t ∈ F, objective A L.z * den d a b (C t) ≤ rect A (C t) := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty hn fun t ht => mul_lt_mul_of_pos_left (h t ht) (hw t ht)
    simp only [C] at hs
    rw [integrate_rect F w A L.x L.y hx hy] at hs
    simp_rw [mul_left_comm (w _) (objective A L.z)] at hs
    rw [← mul_sum,hd',mul_one] at hs
    exact (not_lt_of_ge (gain L)) hs
  obtain ⟨t,ht,he⟩ := hh
  have hu : t ≤ L.t := by
    rcases mem_union.mp (mem_filter.mp ht).1 with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (L.hx i).2
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (L.hy i).2
  exact ⟨t,ht,positive d _ hd hu L.row,positive d _ hd hu L.col,he⟩

end GraphRegularity.Layers
