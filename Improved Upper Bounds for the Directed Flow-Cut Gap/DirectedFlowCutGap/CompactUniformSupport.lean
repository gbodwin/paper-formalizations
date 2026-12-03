import DirectedFlowCutGap.FloorFrequencyFamily
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Nodup

/-! Replace a list containing repeated outcomes by a uniform list indexed by
its distinct support. Flooring the quotas costs at most a factor two. -/
namespace DirectedFlowCutGap.CompactUniformSupport

open scoped BigOperators

variable {A : Type} [DecidableEq A]

private def keys (xs : List A) : List A := xs.dedup

private def frequency (xs : List A) (i : Fin (keys xs).length) : Nat := xs.count ((keys xs).get i)

private def indices (xs : List A) : List (Fin (keys xs).length) :=
  FloorFrequencyFamily.family Finset.univ xs.length (frequency xs)

def compact (xs : List A) : List A := (indices xs).map (keys xs).get

private theorem event_mass (xs : List A) (p : A → Bool) :
    (∑ i ∈ (Finset.univ : Finset (Fin (keys xs).length)).filter (fun i => p ((keys xs).get i) = true),
      frequency xs i) = xs.countP p := by
  calc
    _ = ∑ x ∈ xs.toFinset.filter (fun x => p x = true), xs.count x := by
      refine Finset.sum_bij (fun i _ => (keys xs).get i) ?_ ?_ ?_ ?_
      · intro i valid
        refine Finset.mem_filter.mpr ⟨?_,(Finset.mem_filter.mp valid).2⟩
        exact List.mem_toFinset.mpr (List.mem_dedup.mp (List.get_mem (keys xs) i))
      · intro a _ b _ same
        exact (List.nodup_dedup xs).injective_get same
      · intro x member
        obtain ⟨inSource,accepted⟩ := Finset.mem_filter.mp member
        have inKeys : x ∈ keys xs := List.mem_dedup.mpr (List.mem_toFinset.mp inSource)
        obtain ⟨i,same⟩ := List.mem_iff_get.mp inKeys
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,same.symm ▸ accepted⟩,same⟩
      · intro i _
        rfl
    _ = _ := by simpa using Finset.sum_filter_count_eq_countP (fun x => p x = true) xs

private theorem total (xs : List A) : (∑ i : Fin (keys xs).length, frequency xs i) = xs.length := by
  simpa using event_mass xs (fun _ => true)

theorem compact_horizon (xs : List A) (positive : 0 < xs.length) :
    xs.dedup.length ≤ (compact xs).length ∧ (compact xs).length ≤ 2*xs.dedup.length := by
  change (keys xs).length ≤ (compact xs).length ∧ (compact xs).length ≤ 2*(keys xs).length
  simpa only [compact,indices,List.length_map,Finset.card_univ,Fintype.card_fin] using
    FloorFrequencyFamily.horizon Finset.univ (frequency xs) positive (total xs)

theorem compact_nonempty (xs : List A) (positive : 0 < xs.length) : 0 < (compact xs).length := by
  have inSupport : xs.get ⟨0,positive⟩ ∈ keys xs := List.mem_dedup.mpr (List.get_mem _ _)
  exact (List.length_pos_of_mem inSupport).trans_le (compact_horizon xs positive).1

theorem compact_member {xs : List A} {a : A} (member : a ∈ compact xs) : a ∈ xs := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  exact List.mem_dedup.mp (List.get_mem (keys xs) i)

theorem compact_event (xs : List A) (positive : 0 < xs.length) (p : A → Bool) :
    xs.length*(compact xs).countP p ≤ 2*(compact xs).length*xs.countP p := by
  simp only [compact,indices,List.length_map,List.countP_map]
  have bound := FloorFrequencyFamily.event_bound Finset.univ (frequency xs) positive (total xs)
    (fun i => p ((keys xs).get i))
  rw [event_mass xs p] at bound
  exact bound

end DirectedFlowCutGap.CompactUniformSupport
