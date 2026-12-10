import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! A fixed-cardinality sampling bound for avoiding a uniform family of finite subsets. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

/-- Double counting bounds the number of forbidden subsets wholly contained in
some sample of the prescribed size. Delete one element from each such subset. -/
theorem exists_large_subset_avoiding_uniform_family {A : Type*} [DecidableEq A]
    (ground : Finset A) (family : Finset (Finset A)) (w s : ℕ)
    (wPositive : 0 < w) (wFits : w ≤ s) (sFits : s ≤ ground.card)
    (within : ∀ edge ∈ family, edge ⊆ ground) (size : ∀ edge ∈ family, edge.card = w) :
    ∃ kept ⊆ ground, (∀ edge ∈ family, ¬ edge ⊆ kept) ∧
      Nat.choose ground.card s * (s - kept.card) ≤ family.card * Nat.choose (ground.card - w) (s - w) := by
  classical
  let samples := ground.powersetCard s
  let active (sample : Finset A) := family.filter (fun edge => edge ⊆ sample)
  have total : (∑ sample ∈ samples, (active sample).card) =
      family.card * Nat.choose (ground.card - w) (s - w) := by
    calc
      _ = ∑ sample ∈ samples, ∑ edge ∈ family, if edge ⊆ sample then 1 else 0 := by
        simp only [active,card_filter]
      _ = ∑ edge ∈ family, ((samples.filter fun sample => edge ⊆ sample).card) := by
        rw [sum_comm]
        simp only [card_filter]
      _ = ∑ _edge ∈ family, Nat.choose (ground.card - w) (s - w) := by
        apply sum_congr rfl
        intro edge on
        have fits : edge.card ≤ s := (size edge on).trans_le wFits
        change ((ground.powersetCard s).filter fun candidate => edge ⊆ candidate).card = _
        rw [card_filter_powersetCard_subset edge ground s (within edge on) fits,size edge on]
      _ = _ := by simp
  have nonempty : samples.Nonempty := powersetCard_nonempty.mpr sFits
  obtain ⟨sample,onSamples,minimum⟩ := exists_min_image samples (fun sample => (active sample).card) nonempty
  obtain ⟨sampleInside,sampleSize⟩ := mem_powersetCard.mp onSamples
  have average : Nat.choose ground.card s * (active sample).card ≤
      family.card * Nat.choose (ground.card - w) (s - w) := by
    calc
      _ = ∑ _candidate ∈ samples, (active sample).card := by
        simp [samples]
      _ ≤ ∑ candidate ∈ samples, (active candidate).card := sum_le_sum minimum
      _ = _ := total
  have hasElement (edge : active sample) : (edge : Finset A).Nonempty :=
    card_pos.mp ((size edge (mem_filter.mp edge.property).1).symm ▸ wPositive)
  let pick (edge : active sample) : A := (hasElement edge).choose
  have pickMem (edge : active sample) : pick edge ∈ (edge : Finset A) :=
    (hasElement edge).choose_spec
  let deleted : Finset A := univ.image pick
  have deletedInside : deleted ⊆ sample := by
    intro a ha
    obtain ⟨edge,_,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp edge.property).2 (pickMem edge)
  have deletionSize : deleted.card ≤ (active sample).card :=
    card_image_le.trans (by simp)
  let kept := sample \ deleted
  refine ⟨kept,sdiff_subset.trans sampleInside,?_,?_⟩
  · intro edge on inside
    have activeEdge : edge ∈ active sample := mem_filter.mpr ⟨on,inside.trans sdiff_subset⟩
    let chosen : active sample := ⟨edge,activeEdge⟩
    exact (mem_sdiff.mp (inside (pickMem chosen))).2 (mem_image.mpr ⟨chosen,mem_univ _,rfl⟩)
  · have loss : s - kept.card = deleted.card := by
      have bound := card_le_card deletedInside
      change s - (sample \ deleted).card = deleted.card
      rw [card_sdiff_of_subset deletedInside,sampleSize]
      rw [sampleSize] at bound
      omega
    rw [loss]
    exact (Nat.mul_le_mul_left _ deletionSize).trans average

end OnlineReachabilityPreservers
