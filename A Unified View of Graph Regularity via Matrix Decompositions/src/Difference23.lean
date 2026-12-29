import Count23
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I]

def interBox (A : I → Box U V) (S : Finset I) (c : ℝ) : Box U V :=
  ⟨fun x => ∀ i ∈ S, (A i).row x,fun y => ∀ i ∈ S, (A i).col y,c⟩

theorem cover_iff (A : I → Box U V) (S : Finset I) (c : ℝ) (p : U × V) :
    (interBox A S c).hit p ↔ S ⊆ active A p := by
  constructor
  · exact fun h i hi => mem_filter.mpr ⟨mem_univ _,h.1 i hi,h.2 i hi⟩
  · intro h
    have hh (i) (hi : i ∈ S) := (mem_filter.mp (h hi)).2
    exact ⟨fun i hi => (hh i hi).1,fun i hi => (hh i hi).2⟩

theorem chain_box (A : I → Box U V) (F : Finset (Finset I))
    (hc : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S) :
    ∃ e : Box U V, ∀ p, e.hit p ↔ ∃ S ∈ F, S ⊆ active A p := by
  rcases F.eq_empty_or_nonempty with h|h
  · refine ⟨⟨fun _ => False,fun _ => False,0⟩,?_⟩
    simp [h,Box.hit]
  obtain ⟨S,hS,hmin⟩ := F.exists_min_image card h
  refine ⟨interBox A S 0,fun p => ?_⟩
  rw [cover_iff]
  refine ⟨fun he => ⟨S,hS,he⟩,?_⟩
  rintro ⟨T,hT,hp⟩
  rcases hc S hS T hT with he|he
  · exact he.trans hp
  · rwa [← eq_of_subset_of_card_le he (hmin T hT)]

def remove (b e : Box U V) (z : Bool) : Box U V :=
  if z then ⟨fun x => b.row x ∧ ¬e.row x,b.col,b.c⟩
  else ⟨fun x => b.row x ∧ e.row x,fun y => b.col y ∧ ¬e.col y,b.c⟩

theorem clipped (b e : Box U V) (z : Bool) (p : U × V)
    (h : (remove b e z).hit p) : b.hit p := by
  cases z <;> simp [remove,Box.hit] at * <;> tauto

theorem remove_count (b e : Box U V) (p : U × V) :
    (∑ z, if (remove b e z).hit p then 1 else 0 : ℕ) =
      if b.hit p ∧ ¬e.hit p then 1 else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : e.row p.1 <;> simp [remove,Box.hit,h,and_assoc]

theorem remove_sum (b e : Box U V) (p : U × V) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ z, g ((remove b e z).atP p) =
      if b.hit p ∧ ¬e.hit p then g b.c else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : e.row p.1 <;> by_cases k : e.col p.2 <;>
    by_cases i : b.row p.1 <;> by_cases j : b.col p.2 <;>
    simp [remove,Box.atP,Box.hit,h,k,i,j,hg]

variable [Fintype U] [Fintype V]

theorem base_cut (A : I → Box U V) (hl : Laminar (crowds A)) (i : I) :
    ∃ e : Box U V, ∀ p, (A i).hit p ∧ ¬e.hit p ↔
      (active A p).card ≤ 2 ∧ (A i).hit p := by
  let F := (crowds A).filter (fun S => i ∈ S)
  have chain (S) (hs : S ∈ F) (T) (ht : T ∈ F) : S ⊆ T ∨ T ⊆ S :=
    hl S (mem_filter.mp hs).1 T (mem_filter.mp ht).1 i (mem_filter.mp hs).2 (mem_filter.mp ht).2
  obtain ⟨e,he⟩ := chain_box A F chain
  refine ⟨e,fun p => ?_⟩
  rw [he]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hc => h.2 ?_,h.1⟩
    exact ⟨active A p,mem_filter.mpr ⟨(is_crowd A _).mpr ⟨⟨p,rfl⟩,hc⟩,
      mem_filter.mpr ⟨mem_univ _,h.1⟩⟩,Subset.rfl⟩
  · rintro ⟨hc,h⟩
    refine ⟨h,?_⟩
    rintro ⟨S,hS,hp⟩
    exact ((is_crowd A S).mp (mem_filter.mp hS).1).2.not_ge
      ((card_le_card hp).trans hc)

theorem crowd_cut (A : I → Box U V) (hl : Laminar (crowds A))
    (S : ↥(crowds A)) :
    ∃ e : Box U V, ∀ p, S.val ⊆ active A p ∧ ¬e.hit p ↔ S.val = active A p := by
  let F := (crowds A).filter (fun T => S.val ⊂ T)
  have hc := ((is_crowd A _).mp S.property).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.val.card by omega)
  have chain (P) (hp : P ∈ F) (T) (ht : T ∈ F) : P ⊆ T ∨ T ⊆ P :=
    hl P (mem_filter.mp hp).1 T (mem_filter.mp ht).1 i
      ((mem_filter.mp hp).2.1 hi) ((mem_filter.mp ht).2.1 hi)
  obtain ⟨e,he⟩ := chain_box A F chain
  refine ⟨e,fun p => ?_⟩
  rw [he]
  constructor
  · rintro ⟨hs,h⟩
    by_contra hn
    have he' := hc.trans_le (card_le_card hs)
    exact h ⟨active A p,mem_filter.mpr ⟨(is_crowd A _).mpr ⟨⟨p,rfl⟩,he'⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩⟩,Subset.rfl⟩
  · intro h
    refine ⟨h.subset,?_⟩
    rintro ⟨T,hT,ht⟩
    exact (mem_filter.mp hT).2.2 (ht.trans h.symm.subset)
end Wrap
