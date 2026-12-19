import OnlineReachabilityPreservers.PeakArea
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Each item can exclude one later item. Deleting two items,
chosen by weight, suffices to pay for the entire remaining square. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {I : Type} [LinearOrder I]

def residual (w : I → ℕ) (s : Finset I) : ℕ :=
  ((s.powerset.filter fun f => f.card ≤ 2).image fun f => ∑ i ∈ s \ f, w i).min'
    (by exact ⟨_,mem_image.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩,rfl⟩⟩)

theorem remove (w : I → ℕ) (s : Finset I) :
    ∃ f ⊆ s, f.card ≤ 2 ∧ ∑ i ∈ s \ f, w i = residual w s := by
  obtain ⟨f,h,eq⟩ := mem_image.mp (min'_mem _ (show
    ((s.powerset.filter fun f => f.card ≤ 2).image fun f => ∑ i ∈ s \ f, w i).Nonempty from
    ⟨_,mem_image.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩,rfl⟩⟩))
  exact ⟨f,mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2,eq⟩

theorem remove_le (w : I → ℕ) (s : Finset I) {f : Finset I} (hf : f.card ≤ 2) :
    residual w s ≤ ∑ i ∈ s \ f, w i := by
  have eq : s \ f = s \ (s ∩ f) := by ext;simp
  rw [eq]
  apply min'_le
  exact mem_image.mpr ⟨s ∩ f,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,
    (card_le_card inter_subset_right).trans hf⟩,rfl⟩

theorem squared (w c : I → ℕ) (s : Finset I)
    (pay : ∀ t ⊆ s, ∀ i ∈ t, (∀ j ∈ t, i ≤ j) → w i * residual w t ≤ c i) :
    residual w s ^ 2 ≤ 2*∑ i ∈ s, c i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with eq|ne
    · subst s
      have h := remove_le w ∅ (f := ∅) (by simp)
      simp at h
      simp [h]
    let a := s.min' ne
    have ha : a ∈ s := min'_mem _ _
    have low := pay s (Subset.refl _) a ha (fun j hj => min'_le s j hj)
    let t := s.erase a
    have sub : t ⊆ s := erase_subset ..
    have upper := ih t (erase_ssubset ha) (fun u hu => pay u (hu.trans sub))
    obtain ⟨f,_,hf,eq⟩ := remove w t
    have step : residual w s ≤ w a + residual w t := by
      refine (remove_le w s hf).trans ?_
      rw [← eq,← sum_insert (show a ∉ t \ f from fun h =>
        (mem_erase.mp (mem_sdiff.mp h).1).1 rfl)]
      apply sum_le_sum_of_subset
      intro x hx
      obtain ⟨on,off⟩ := mem_sdiff.mp hx
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun h =>
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,on⟩,off⟩)
    rw [← add_sum_erase _ _ ha]
    change _ ≤ 2*(c a + ∑ i ∈ t, c i)
    nlinarith [Nat.mul_le_mul_right (residual w s) step,
      sq_nonneg ((residual w s : ℤ) - (residual w t : ℤ))]

end OnlineReachabilityPreservers.PeakCount
