import Result24
noncomputable section
open scoped Classical
open Finset
namespace Wrap
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
variable (B : I → Box V V) (x : T → V)
def rowVec (S : ↥(signatures B)) (t : T) : ℝ :=
  if (interBox B S 1).row (x t) then 1 else 0
def rowSpace := Submodule.span ℝ (Set.range (rowVec B x))
def level (y : V) (S : Finset I) (t : T) : ℝ :=
  if active B (x t,y) = S then 1 else 0

omit [Fintype T] in
theorem containing (y : V) (S : Finset I) (hs : S ∈ signatures B) :
    (fun t => if S ⊆ active B (x t,y) then (1:ℝ) else 0) ∈ rowSpace B x := by
  by_cases h : (interBox B S 1).col y
  · have r : rowVec B x ⟨S,hs⟩ ∈ rowSpace B x := Submodule.subset_span ⟨_,rfl⟩
    convert r using 1
    funext t
    simp only [rowVec,← cover_iff B S 1,Box.hit,h,and_true]
  · convert (rowSpace B x).zero_mem using 1
    funext t
    simp only [← cover_iff B S 1,Box.hit,h,and_false,ite_false,Pi.zero_apply]

omit [Fintype T] in
theorem level_mem (y : V) (S : Finset I) (hs : S ∈ signatures B) :
    level B x y S ∈ rowSpace B x := by
  let F := (signatures B).filter fun T => S ⊂ T
  have e : level B x y S = (fun t => if S ⊆ active B (x t,y) then (1:ℝ) else 0) -
      ∑ T ∈ F, level B x y T := by
    funext t
    rw [Pi.sub_apply,Finset.sum_apply]
    simp only [level,sum_ite_eq, F,mem_filter]
    by_cases a : S ⊆ active B (x t,y)
    · have ha : active B (x t,y) ∈ signatures B :=
        (realized B _).mpr ⟨⟨_,rfl⟩,((realized B S).mp hs).2.trans_le (card_le_card a)⟩
      by_cases eq : active B (x t,y) = S
      · simp [eq]
      · simp [ha,eq,a,Finset.ssubset_iff_subset_ne.mpr ⟨a,Ne.symm eq⟩]
    · have nev : active B (x t,y) ≠ S := fun e => a (e ▸ Subset.rfl)
      have ns : ¬ S ⊂ active B (x t,y) := fun h => a h.1
      simp [a,nev,ns]
  rw [e]
  apply (rowSpace B x).sub_mem (containing B x y S hs)
  apply (rowSpace B x).sum_mem
  intro T ht
  exact level_mem y T (mem_filter.mp ht).1
termination_by Fintype.card I - S.card
decreasing_by
  have h := card_lt_card (mem_filter.mp ht).2
  have h' := card_le_univ T
  omega

omit [Fintype T] in
theorem transform_mem (y : V) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (fun t => f (value B (x t,y))) ∈ rowSpace B x := by
  have e : (fun t => f (value B (x t,y))) =
      ∑ S ∈ signatures B, f (∑ i ∈ S, (B i).c) • level B x y S := by
    funext t
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,level,mul_ite,mul_one,mul_zero,sum_ite_eq]
    have h : value B (x t,y) = ∑ i ∈ active B (x t,y), (B i).c := by
      simp only [value,active,sum_filter,Box.atP]
    rw [h]
    by_cases a : active B (x t,y) = ∅
    · simp [a,hf]
    exact (ite_eq_left ((realized B _).mpr ⟨⟨_,rfl⟩,card_pos.mpr (nonempty_iff_ne_empty.mpr a)⟩)).symm
  rw [e]
  exact (rowSpace B x).sum_mem (fun S hs => (rowSpace B x).smul_mem _ (level_mem B x y S hs))

theorem identity_cost (y : T → V) (f : ℝ → ℝ) (hf : f 0 = 0)
    (he : ∀ i j, f (value B (x i,y j)) = if i=j then 1 else 0) :
    Fintype.card T ≤ (signatures B).card := by
  have ht : rowSpace B x = ⊤ := by
    refine top_unique (fun g _ => Pi.single_induction (fun v : T → ℝ => v ∈ rowSpace B x) g
      (rowSpace B x).zero_mem (fun _ _ => (rowSpace B x).add_mem) ?_)
    intro j z
    convert (rowSpace B x).smul_mem z (transform_mem B x (y j) f hf) using 1
    funext i
    simp [he,Pi.single_apply]
  have hm := finrank_span_le_card (R:=ℝ) (Set.range (rowVec B x))
  rw [← rowSpace,ht,finrank_top,Module.finrank_pi,Set.toFinset_card] at hm
  simpa using hm.trans (Fintype.card_range_le (rowVec B x))
end Wrap
