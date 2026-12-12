import LightEFTSpanners.CorrectedLaminarReduction

/-! Each cut meeting the positive unpurchased support must reach
the full connectivity threshold. At least one pair of replacements
also meets that support on both sides. -/
namespace LightEFTSpanners.HalfSupport
open Finset
variable {U I : Type*} [DecidableEq U] {a b : I → U} {S T : Finset U}

def Touch (a b : I → U) (S : Finset U) := ∃ i, Cross S (a i) (b i)

omit [DecidableEq U] in
theorem stays (h : ¬ Touch a b S) (i : I) : a i ∈ S ↔ b i ∈ S := by
  constructor
  · exact fun ha => Classical.byContradiction fun hb => h ⟨i,Or.inl ⟨ha,hb⟩⟩
  · exact fun hb => Classical.byContradiction fun ha => h ⟨i,Or.inr ⟨hb,ha⟩⟩

theorem touch_pair (hs : Touch a b S) (ht : Touch a b T) :
    (Touch a b (S ∩ T) ∧ Touch a b (S ∪ T)) ∨
    (Touch a b (S \ T) ∧ Touch a b (T \ S)) := by
  by_contra hn
  rw [not_or,not_and_or,not_and_or] at hn
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  rcases hn with ⟨h|h,g|g⟩
  · have e := stays h i
    have f := stays g i
    simp only [mem_sdiff,mem_inter] at e f
    unfold Cross at hi
    tauto
  · have e := stays h j
    have f := stays g j
    simp only [mem_sdiff,mem_inter] at e f
    unfold Cross at hj
    tauto
  · have e := stays h j
    have f := stays g j
    simp only [mem_sdiff,mem_union] at e f
    unfold Cross at hj
    tauto
  · have e := stays h i
    have f := stays g i
    simp only [mem_sdiff,mem_union] at e f
    unfold Cross at hi
    tauto

def Dominates (S T P Q : Finset U) :=
  ∀ u v, mark (Cross P u v) + mark (Cross Q u v) ≤
    mark (Cross S u v) + mark (Cross T u v)

theorem cut_pairs (S T : Finset U) :
    Dominates S T (S ∩ T) (S ∪ T) ∧ Dominates S T (S \ T) (T \ S) := by
  constructor <;> intro u v <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    by_cases hu' : u ∈ T <;> by_cases hv' : v ∈ T <;>
    norm_num [mark,Cross,hu,hv,hu',hv',mem_sdiff]

end LightEFTSpanners.HalfSupport
