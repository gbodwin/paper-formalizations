import OnlineReachabilityPreservers.SpanFourteen

/-! Constant retention at full cutoffs seven through fifteen, with output averages and the full benchmark. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset

/-- The benchmark here is the input's own full-k mass. All four
regularity bounds are computed at the output averages. -/
theorem regularization_list_output_average_full_seven_to_fifteen_constant {n p k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 15)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ 74104694636544*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  by_cases small : k ≤ 14
  · obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_full_seven_to_fourteen_constant lo small rows ss free positive
    exact ⟨v,hv,q,hq,out,nd,ok,mass.trans (Nat.mul_le_mul_right _ (by decide)),cap,caps⟩
  have input : BridgeFree (Before rows) (max k ((1+2)*(1+3)+1)) := fun _ le => free (by omega)
  have eq : k = 15 := by omega
  subst k
  exact regularization_list_output_average_full_reserve (g := 1) (by decide) (by decide) rows ss input positive

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_full_seven_to_fifteen_constant {n p k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 15)
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → BridgeFree (Before other) k →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
        M ≤ 74104694636544*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p k false hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_full_seven_to_fifteen_constant lo hi
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_full_seven_to_fifteen_constant {n p k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 15)
    (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ BridgeFree (Before paths) k) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → BridgeFree (Before other) k →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        BridgeFree (Before clean) k ∧
        M ≤ (18*74104694636544)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) false hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := k)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by omega) hn hp dense
      (fun _ => regularization_list_output_average_full_seven_to_fifteen_constant lo hi
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
