import VFTEmulators.PrefixOnline
namespace VFTEmulators.Chrono
open Finset
noncomputable section
variable {I : Type} [DecidableEq I]
def byTime (E : Finset I) (time : I → ℕ) :=
  E.toList.mergeSort fun a b => decide (time a ≤ time b)

def first (E : Finset I) (time : I → ℕ) (q : ℕ) :=
  ((byTime E time).take q).toFinset

theorem first_le (E : Finset I) (time : I → ℕ) (q : ℕ) : (first E time q).card ≤ q :=
  (List.toFinset_card_le _).trans (List.length_take_le ..)

theorem first_sub (E : Finset I) (time : I → ℕ) (q : ℕ) : first E time q ⊆ E := by
  intro x m
  exact mem_toList.mp (List.mem_mergeSort.mp (List.mem_of_mem_take (List.mem_toFinset.mp m)))

theorem filled {E : Finset I} {time : I → ℕ} {q : ℕ} {x : I}
    (m : x ∈ E) (no : x ∉ first E time q) :
    q ≤ (E.filter fun y => time y < time x).card + (E.filter fun y => time y = time x).card := by
  let l := byTime E time
  have nd : l.Nodup := (List.mergeSort_perm ..).nodup_iff.mpr E.nodup_toList
  have ord : l.Pairwise (fun a b => time a ≤ time b) :=
    (List.pairwise_mergeSort (le := fun a b => decide (time a ≤ time b))
      (fun _ _ _ h g => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g)))
      (fun a b => by simp [le_total]) E.toList).imp (fun h => of_decide_eq_true h)
  have h : x ∈ l := List.mem_mergeSort.mpr (mem_toList.mpr m)
  have miss : x ∉ l.take q := fun hx => no (List.mem_toFinset.mpr hx)
  have late : x ∈ l.drop q := by
    rw [← List.take_append_drop q l] at h
    exact (List.mem_append.mp h).resolve_left miss
  have len : q ≤ l.length := by
    by_contra! fail
    rw [List.take_of_length_le fail.le] at miss
    exact miss h
  rw [← List.take_append_drop q l] at ord
  have sub : first E time q ⊆ (E.filter fun y => time y < time x) ∪
      (E.filter fun y => time y = time x) := by
    intro y my
    have early := (List.pairwise_append.mp ord).2.2 y (List.mem_toFinset.mp my) x late
    have old := first_sub E time q my
    rcases early.eq_or_lt with a|b
    · exact mem_union_right _ (mem_filter.mpr ⟨old,a⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨old,b⟩)
  have a := (card_le_card sub).trans (card_union_le ..)
  change (l.take q).toFinset.card ≤ _ at a
  rw [List.toFinset_card_of_nodup nd.take,List.length_take,min_eq_left len] at a
  exact a
end
end VFTEmulators.Chrono
