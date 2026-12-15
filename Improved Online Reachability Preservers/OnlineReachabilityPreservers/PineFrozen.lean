import OnlineReachabilityPreservers.PineCounts

/-! Fractional certificates and necessary overlap laws for both modes at the starting averages. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
open Birch
open scoped Sigma.Lex
variable {n p k : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

theorem wide_pays {I V : Type} [LinearOrder I] [LinearOrder V] {rows : I → List V}
    {U : Finset (I × V)} {M : ℕ} (h : Wide U (supports rows half k U) (61*(M:ℝ)/120)) :
    ∃ S ⊆ U, Pays rows half k M S := by
  obtain ⟨S,sub,amt,ok⟩ := h
  have le : 61*(M:ℝ) ≤ 120*(S.card:ℝ) := by linarith
  exact ⟨S,sub,Maple.pays sub (by exact_mod_cast le) ok⟩

theorem indexed (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (test : Test (defects paths half k) (∑ i, (paths i).length)) :
    Clean paths half k := by
  obtain ⟨A,B,va,pb,many⟩ := trim paths ss hn hp dense long rfl
  refine regularization_list_frozen_of_split_budget paths ss hn hp dense long ⟨A,B,va,pb,?_⟩
  exact wide_pays (restricted test (Birch.mono half k A B) (fun _ => Birch.inside) many)

theorem distinct (ext : Function.Injective paths) (ne : ∀ i, paths i ≠ [])
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (free : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (test : Test (defects paths half k) (∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ l ≤ p, ∃ clean : Fin l → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 120*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed paths ext ne ss free two hn hp dense
    (by decide) (fun long => indexed ss hn hp dense long test)

theorem necessary (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (fail : ¬ Clean paths half k) :
    let M := ∑ i, (paths i).length
    ∃ A B, (A : Finset _).card ≤ n ∧ (B : Finset _).card ≤ p ∧
      let R := cells (pieces paths) A B
      5*M ≤ 6*R.card ∧ ∀ U ⊆ R, Spread U (supports (pieces paths) half k U) (61*(M:ℝ)/120) := by
  obtain ⟨A,B,va,pb,many⟩ := trim paths ss hn hp dense long rfl
  refine ⟨A,B,va,pb,many,fun U sub => all_sizes (fun _ => Birch.inside) ?_⟩
  intro h
  obtain ⟨S,part,paid⟩ := wide_pays h
  exact fail (regularization_list_frozen_of_split_budget paths ss hn hp dense long
    ⟨A,B,va,pb,S,part.trans sub,paid⟩)

end
end OnlineReachabilityPreservers.Pine
