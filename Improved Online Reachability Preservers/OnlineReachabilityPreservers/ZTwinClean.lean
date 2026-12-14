import OnlineReachabilityPreservers.ZTwinRecord

/-! Both interpretations of the maximum are attained by the same
input. The smaller family uses the original mass and budgets in all caps. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Finset
variable {n p k : ℕ} {half : Bool} {s : ℝ} {paths : Fin p → List (Fin n)}

def Works (half : Bool) (k n p R : ℕ) : Prop :=
  ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
    (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
    (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
    let M := ∑ i, (paths i).length
    R*max n p ≤ M ∧
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean

theorem Record.works {R : ℕ} (r : Record half k paths s) (two : 2 ≤ k) (large : 8 ≤ R)
    (big : R*max n p ≤ ∑ i, (paths i).length) : Works half k n p R := by
  have high := (Nat.mul_le_mul_right _ large).trans big
  obtain ⟨inj,ne⟩ := r.literal two high
  have valid := fun i => And.intro (ne i) (r.ss i)
  refine ⟨paths,inj,valid,r.ok,?_,big,?_⟩
  · intro other ss ok
    have h := r.top n le_rfl p le_rfl r.hn r.hp other ss ok
    rw [r.eq] at h
    exact_mod_cast h
  apply regularization_list_frozen_distinct_of_sequential_clipping_half_mass paths inj valid
    r.ok two r.hn r.hp (by omega)
  intro M L D
  have b : 2*(listLengthExcess paths L+listDegreeExcess paths D) ≤ M := r.loss high
  have d : listDegreeExcess (fun i => (paths i).take L) D ≤ listDegreeExcess paths D := by
    unfold listDegreeExcess
    apply sum_le_sum
    intro v _
    apply Nat.sub_le_sub_right _ D
    apply card_le_card
    intro i h
    simp only [mem_occurrences,List.mem_toFinset] at *
    exact List.mem_of_mem_take h
  omega

end OnlineReachabilityPreservers.Twin
