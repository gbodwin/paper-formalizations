import Directed.DP
namespace Directed.Program
open Finset Witness
variable {V K : Type} [LinearOrder V] [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} [DecidableRel G] {u : V → K} {a b : V}

omit [Fintype V] in
theorem distinct_le (hu : ∀ x, 0 ≤ u x) (t : List V) : ∑ x ∈ t.toFinset, u x ≤ len u t := by
  induction t with
  | nil => simp [len]
  | cons x t ih =>
    simp only [len,List.map_cons,List.sum_cons,List.toFinset_cons]
    by_cases h : x ∈ t.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hu _))
    rw [sum_insert h]
    exact add_le_add le_rfl ih

def metric (G : V → V → Prop) [DecidableRel G] (u : V → K) (a b : V) :=
  match best G univ u a b with
  | none => 1
  | some t => min 1 (len u t)

theorem metric_le (hu : ∀ x, 0 ≤ u x) {S : Finset V} (h : Can G S a b) :
    metric G u a b ≤ ∑ x ∈ S, u x := by
  obtain ⟨t,he,hc⟩ := best_min hu (subset_univ _) h
  rw [metric,he]
  exact (min_le_right _ _).trans hc

theorem metric_spec (G : V → V → Prop) [DecidableRel G] (hu : ∀ x, 0 ≤ u x) (a b : V) :
    metric G u a b = 1 ∨ ∃ S, Can G S a b ∧ metric G u a b = ∑ x ∈ S, u x := by
  cases e : best G univ u a b with
  | none => exact .inl (by rw [metric,e])
  | some t =>
    rcases le_total 1 (len u t) with he | he
    · exact .inl (by simp [metric,e,min_eq_left he])
    have hc := (dp_path e).1.can (S := t.toFinset) fun _ h => List.mem_toFinset.mpr h
    exact .inr ⟨_,hc,le_antisymm (metric_le hu hc) ((distinct_le hu t).trans_eq
      (by simp [metric,e,min_eq_right he]))⟩

theorem metric_far (hu : ∀ x, 0 ≤ u x) :
    1 ≤ metric G u a b ↔ Far G u a b := by
  refine ⟨fun h _ hs => h.trans (metric_le hu hs),fun h => ?_⟩
  rcases metric_spec G hu a b with e | ⟨S,hs,e⟩
  · exact e.ge
  exact (h _ hs).trans_eq e.symm

theorem metric_label (hu : ∀ x, 0 ≤ u x) (h : Far G u a b) :
    Label G u (metric G u a) a b := by
  have hi (x) : metric G u a x ≤ 1 := by unfold metric; split; exact le_rfl; exact min_le_left _ _
  refine ⟨?_,hi,?_,?_,(metric_far hu).mpr h,?_⟩
  · intro x
    rcases metric_spec G hu a x with e | ⟨S,_,e⟩
    · exact zero_le_one.trans_eq e.symm
    exact (sum_nonneg (s := S) fun x _ => hu x).trans_eq e.symm
  · intro x y edge
    rcases metric_spec G hu a x with e | ⟨S,hs,e⟩
    · exact (hi y).trans (e.symm.trans_le (le_add_of_nonneg_right (hu x)))
    have hc := metric_le hu ((hs.mono (subset_insert x S)).join (mem_insert_self _ _) (.edge edge))
    rw [e]
    refine hc.trans ?_
    by_cases hx : x ∈ S
    · rw [insert_eq_of_mem hx]
      exact le_add_of_nonneg_right (hu x)
    rw [sum_insert hx,add_comm]
  · intro y e
    simpa using metric_le hu (.edge e : Can G ∅ a y)
  · rintro rfl
    exact zero_lt_one.not_ge (by simpa using h ∅ (.refl a))
end Directed.Program
