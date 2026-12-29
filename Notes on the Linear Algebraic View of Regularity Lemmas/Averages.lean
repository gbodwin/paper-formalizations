import Density
import Spectral
noncomputable section
namespace BlockMeans
open Notes Finset
open scoped Classical
variable {V : Type*} {P : Parts V}
def approx (P : Parts V) (c : Pair V → ℝ) :=
  ∑ p ∈ P ×ˢ P, c p • box p.1 p.2

theorem on_cells (hp : Partition P) (c : Pair V → ℝ) :
    OnBlocks (approx P c) P c := by
  intro U hu W hw x hx y hy
  rw [approx, Matrix.sum_apply, sum_eq_single_of_mem (U,W) (mem_product.mpr ⟨hu,hw⟩)]
  · simp [box,hx,hy]
  intro p hm hne
  have h : ¬ (x ∈ p.1 ∧ y ∈ p.2) := fun hs => hne (Prod.ext
    (same_part hp.1.1 (mem_product.mp hm).1 hu hs.1 hx)
    (same_part hp.1.1 (mem_product.mp hm).2 hw hs.2 hy))
  simp [box,h]

theorem in_span (P : Parts V) (c : Pair V → ℝ) :
    approx P c ∈ Submodule.span ℝ {M | ∃ U ∈ P, ∃ W ∈ P, M = box U W} := by
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨p.1,(mem_product.mp hp).1,p.2,(mem_product.mp hp).2,rfl⟩

variable [Fintype V]
theorem orthogonal (hp : Partition P) (A : Mat V V) (M : Mat V V)
    (hm : M ∈ Submodule.span ℝ {B | ∃ U ∈ P, ∃ W ∈ P, B = box U W}) :
    (frob V V).dot M (A - approx P (Density.mean A)) = 0 := by
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨U,hu,W,hw,rfl⟩ := h
    rw [dot_box]
    have h : rect (approx P (Density.mean A)) U W = rect A U W := by
      rw [← Density.product A (U,W)]
      calc
        _ = ∑ _ ∈ U, ∑ _ ∈ W, Density.mean A (U,W) :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
            on_cells hp _ U hu W hw x hx y hy
        _ = _ := by simp [area]; ring
    simp only [rect,Matrix.sub_apply,sum_sub_distrib,sub_eq_zero]
    exact h.symm
  | zero => exact Geometry.zero_left _ _
  | add a b _ _ ha hb => rw [Geometry.add,ha,hb,zero_add]
  | smul r a _ ha => rw [Geometry.scale,ha,mul_zero]

theorem projection (hp : Partition P) (A B : Mat V V)
    (hb : B ∈ Submodule.span ℝ {M | ∃ U ∈ P, ∃ W ∈ P, M = box U W}) :
    (∀ M ∈ Submodule.span ℝ {N | ∃ U ∈ P, ∃ W ∈ P, N = box U W},
      (frob V V).dot M (A - B) = 0) ↔ B = approx P (Density.mean A) := by
  refine ⟨fun h => ?_,by rintro rfl; exact orthogonal hp A⟩
  let D := B - approx P (Density.mean A)
  have hm := Submodule.sub_mem _ hb (in_span P (Density.mean A))
  have h1 := h D hm
  have h2 := orthogonal hp A D hm
  rw [Geometry.comm,Geometry.sub] at h1 h2
  apply sub_eq_zero.mp
  apply (frob V V).definite
  change (frob V V).dot (B-_) D = _
  rw [Geometry.sub]
  linarith
end BlockMeans
