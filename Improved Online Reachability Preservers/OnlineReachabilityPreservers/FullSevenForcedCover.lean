import OnlineReachabilityPreservers.FullSevenForcedTurns
import OnlineReachabilityPreservers.FullSevenTriangleErasure

/-! Pair intersecting six-element sets, then charge the disjoint remainder. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
namespace ForcedTurn
variable {α : Type*} [DecidableEq α] {U : Finset α}

theorem paired_cover (E : Finset (Finset α)) (large : ∀ e ∈ E, 6 ≤ e.card)
    (inside : ∀ e ∈ E, e ⊆ U) :
    ∃ D : Finset α, 12*D.card ≤ 6*E.card + U.card ∧ ∀ e ∈ E, ∃ a ∈ D, a ∈ e := by
  classical
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases pair : ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ ∃ a ∈ e, a ∈ f
    · obtain ⟨e,he,f,hf,ne,a,ha,hb⟩ := pair
      let R := (E.erase e).erase f
      have sub : R ⊆ E := (erase_subset ..).trans (erase_subset ..)
      have card : R.card+2 = E.card := by
        have h := card_erase_add_one he
        have h' := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hf⟩ : f ∈ E.erase e)
        unfold R
        omega
      obtain ⟨D,budget,hit⟩ := ih R (Finset.ssubset_iff_subset_ne.mpr
        ⟨sub,fun eq => by rw [eq] at card; omega⟩)
        (fun g h => large g (sub h)) (fun g h => inside g (sub h))
      refine ⟨insert a D,by have := card_insert_le a D; omega,?_⟩
      intro g hg
      by_cases ge : g = e
      · subst g; exact ⟨a,mem_insert_self ..,ha⟩
      by_cases gf : g = f
      · subst g; exact ⟨a,mem_insert_self ..,hb⟩
      obtain ⟨x,hx,mem⟩ := hit g (mem_erase.mpr ⟨gf,mem_erase.mpr ⟨ge,hg⟩⟩)
      exact ⟨x,mem_insert_of_mem hx,mem⟩
    have dis : (E : Set (Finset α)).PairwiseDisjoint id := by
      intro e he f hf ne
      exact disjoint_left.mpr fun a ha hb => pair ⟨e,he,f,hf,ne,a,ha,hb⟩
    have room : 6*E.card ≤ U.card := calc
      _ = ∑ _e ∈ E, 6 := by simp [mul_comm]
      _ ≤ ∑ e ∈ E, (id e).card := sum_le_sum large
      _ = (E.biUnion id).card := (card_biUnion dis).symm
      _ ≤ U.card := card_le_card (biUnion_subset.mpr inside)
    have nonempty (e : E) : e.val.Nonempty := card_pos.mp (by have := large e e.property; omega)
    choose a ha using nonempty
    refine ⟨univ.image a,?_,?_⟩
    · have bound : (univ.image a).card ≤ E.card :=
        card_image_le.trans (by simp)
      omega
    intro e he
    exact ⟨a ⟨e,he⟩,mem_image_of_mem a (mem_univ _),ha ⟨e,he⟩⟩

theorem charged_cover (E : Finset (Finset α)) (large : ∀ e ∈ E, 6 ≤ e.card)
    (inside : ∀ e ∈ E, e ⊆ U) (F : α → Finset α)
    (charge : ∀ e ∈ E, 2 ≤ (U.filter fun x => F x = e).card) :
    ∃ D : Finset α, 3*D.card ≤ U.card ∧ ∀ e ∈ E, ∃ a ∈ D, a ∈ e := by
  classical
  let fibers (e : Finset α) := U.filter fun x => F x = e
  have dis : (E : Set (Finset α)).PairwiseDisjoint fibers := by
    intro e _ f _ ne
    exact disjoint_left.mpr fun x he hf =>
      ne ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)
  have twice : 2*E.card ≤ U.card := calc
    _ = ∑ _e ∈ E, 2 := by simp [mul_comm]
    _ ≤ ∑ e ∈ E, (fibers e).card := sum_le_sum charge
    _ = (E.biUnion fibers).card := (card_biUnion dis).symm
    _ ≤ U.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)
  obtain ⟨D,bound,hit⟩ := paired_cover E large inside
  exact ⟨D,by omega,hit⟩

end ForcedTurn
end OnlineReachabilityPreservers
