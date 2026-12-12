import OnlineReachabilityPreservers.PeelExtension

/-! One color suffices after all removed points have been restored. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset
variable {α : Type*} [DecidableEq α] {r : ℕ} {E : Finset (Finset α)} {U : Finset α}

omit [DecidableEq α] in
theorem Test.of_weight {d : ℕ} (large : ∀ e ∈ E, e.Nonempty)
    (few : 2*(∑ e ∈ E, r^(d+1-e.card)) ≤ r^d*U.card) : Test U E r :=
  fun _ _ _ _ => ⟨d,E,large,fun e he _ => ⟨e,he,Subset.rfl⟩,few⟩

omit [DecidableEq α] in
theorem Test.of_no_core (no : ∀ S ⊆ U, U.card < 2*S.card → ∃ x ∈ S, ¬ Star E S x r) :
    Test U E r := by
  intro S sub big rich
  obtain ⟨x,m,h⟩ := no S sub big
  exact (h (rich x m)).elim

theorem Test.avoid [Fintype α] (test : Test U E r) (pos : 0 < r)
    (large : ∀ e ∈ E, e.Nonempty) :
    ∃ D : Finset α, U.card + 2*r*(U ∩ D).card ≤ 2*r*U.card ∧
      ∀ e ∈ E, ∃ x ∈ e, x ∈ D := by
  classical
  obtain ⟨f,B,small,valid⟩ := color large pos test (Subset.refl U)
  let A := U \ B
  let C (c : Fin r) := A.filter (fun x => f x = c)
  obtain ⟨c,_,maxi⟩ := exists_max_image (univ : Finset (Fin r)) (fun c => (C c).card)
    ⟨⟨0,pos⟩,mem_univ _⟩
  have bound : A.card ≤ r*(C c).card := by
    have total := sum_le_sum maxi
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
    rw [card_eq_sum_card_fiberwise (s := A) (t := univ) (f := f) (fun _ _ => mem_univ _)]
    exact total
  refine ⟨(C c)ᶜ,?_,?_⟩
  · have h : (U ∩ (C c)ᶜ).card + (C c).card = U.card := by
      rw [← sdiff_eq_inter_compl]
      exact card_sdiff_add_card_eq_card ((filter_subset ..).trans (sdiff_subset ..))
    have loss : U.card ≤ A.card+B.card := by
      have := card_sdiff_add_card_inter U B
      have low : (U ∩ B).card ≤ B.card := card_le_card inter_subset_right
      unfold A
      omega
    nlinarith only [congrArg (2*r*·) h,loss,small,bound]
  intro e m
  by_contra! miss
  have kept (x) (hx : x ∈ e) : x ∈ A ∧ f x = c :=
    mem_filter.mp (show x ∈ C c by simpa using miss x hx)
  obtain ⟨x,hx,del⟩ := valid e m (fun x hx => (mem_sdiff.mp (kept x hx).1).1) c
    (fun x hx => (kept x hx).2)
  exact (mem_sdiff.mp (kept x hx).1).2 del

end OnlineReachabilityPreservers.Peel
