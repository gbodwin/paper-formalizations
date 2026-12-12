import LightEFTSpanners.CorrectedRationalPerturbation
import LightEFTSpanners.CorrectedBinaryEdges

/-! Decompose the actual cut sum into purchased edges and positive
unbought coordinates. All changes of those coordinates keep the same
decomposition, including changes setting some of them to zero. -/
namespace LightEFTSpanners.HalfSupport
noncomputable section
open SimpleGraph Finset SeedRounding ConnectivityCuts Raw Raw.Binary
variable {n : ℕ} {G : SimpleGraph (Fin n)} {F D : Finset (Key n)} {x : Key n → ℚ}
attribute [local instance] Classical.propDecidable

def src (D : Finset (Key n)) (e : D) := (ends e.val).1
def dst (D : Finset (Key n)) (e : D) := (ends e.val).2
def active (G : SimpleGraph (Fin n)) (F : Finset (Key n)) (x : Key n → ℚ) :=
  G.edgeFinset.filter fun e => e ∉ F ∧ 0 < x e

def readOn (D : Finset (Key n)) (x : Key n → ℚ) (i : D) := x i.val
def replaceOn (D : Finset (Key n)) (x : Key n → ℚ) (y : D → ℚ) (e : Key n) :=
  if h : e ∈ D then y ⟨e,h⟩ else x e

def purchased (F : Finset (Key n)) := row (src F) (dst F) (fun _ => 1)

theorem fixed_cost (F : Finset (Key n)) : Fixed (purchased F) :=
  fun _ _ _ _ h => dominates_row h (fun _ => zero_le_one)

theorem integral_cost (F : Finset (Key n)) (S : Finset (Fin n)) : Integral (purchased F S) := by
  unfold purchased row
  simp only [mul_one]
  exact integral_sum fun _ _ => integral_mark _

theorem cross_key (S : Finset (Fin n)) (i : D) :
    Cross S (src D i) (dst D i) ↔ Crosses (↑S) i.val := by
  have h := crosses_pair (↑S) (ends i.val).1 (ends i.val).2
  rw [ends_key] at h
  exact h.symm

theorem read_row (D : Finset (Key n)) (x : Key n → ℚ) (S : Finset (Fin n)) :
    row (src D) (dst D) (readOn D x) S = ∑ e ∈ D, mark (Crosses (↑S) e) * x e := by
  unfold row
  apply sum_bij (fun i _ => i.val)
  · exact fun i _ => i.property
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun e he => ⟨⟨e,he⟩,mem_univ _,rfl⟩
  · intro i _
    rw [cross_key]
    rfl

theorem lift_sum {A : Type*} [DecidableEq A] {D E : Finset A} (h : D ⊆ E) (f : A → ℚ) :
    ∑ e ∈ D, f e = ∑ e ∈ E, if e ∈ D then f e else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

theorem split_cut (hf : F ⊆ G.edgeFinset) (hx : Box x)
    (S : Finset (Fin n)) (y : Key n → ℚ)
    (hy : ∀ e ∉ active G F x, y e = x e) :
    ∑ e ∈ edges G ↑S, fraction F y e =
      purchased F S + row (src (active G F x)) (dst (active G F x))
        (readOn (active G F x) y) S := by
  have hd : active G F x ⊆ G.edgeFinset := filter_subset _ _
  have he : purchased F S = row (src F) (dst F) (readOn F (fun _ => 1)) S := rfl
  rw [he,read_row,read_row,lift_sum hf,lift_sum hd,← sum_add_distrib,edges,sum_filter]
  refine sum_congr rfl fun e he => ?_
  by_cases hF : e ∈ F
  · have h : e ∉ active G F x := by simp [active,hF]
    simp [fraction,mark,hF,h]
  · by_cases h : e ∈ active G F x
    · simp [fraction,mark,hF,h,ite_mul]
    · have hz : x e = 0 := le_antisymm (le_of_not_gt fun hp =>
        h (mem_filter.mpr ⟨he,hF,hp⟩)) (hx e).1
      simp [fraction,hF,h,hy e h,hz]

theorem replace_read (D : Finset (Key n)) (x : Key n → ℚ) (y : D → ℚ) :
    readOn D (replaceOn D x y) = y := by
  funext i
  simp [readOn,replaceOn,i.property]

end
end LightEFTSpanners.HalfSupport
