import OnlineReachabilityPreservers.ReturnStartsBudget
import OnlineReachabilityPreservers.RowBandCleaning

/-! For small path budgets, an upper degree bound suffices after a
constant loss of mass. The reference mass can exceed the current mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Finset AllCrossings
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M : ℕ} {I V : Type} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem slots (rows : I → List V) (hp : 0 < p) (fit : Fintype.card I ≤ 2*p) :
    ∃ s : Finset I, s.card ≤ p ∧ (∑ i, (rows i).length) ≤ 2 * ∑ i ∈ s, (rows i).length := by
  by_cases big : p ≤ Fintype.card I
  · obtain ⟨s,eq,cost⟩ := exists_weighted_support_of_card (fun i => (rows i).length) big
    refine ⟨s,eq.le,Nat.le_of_mul_le_mul_left ?_ hp⟩
    exact cost.trans ((Nat.mul_le_mul_right _ fit).trans_eq (by ring))
  exact ⟨univ,by rw [card_univ]; omega,by omega⟩

theorem take_slots {rows : I → List V} (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (hp : 0 < p) (fit : Fintype.card I ≤ 2*p)
    (len : ∀ i, p * (rows i).length ≤ 4*M)
    (cap : ∀ v, Fintype.card V * (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M) :
    ∃ q ≤ p, ∃ out : Fin q → List (Fin (Fintype.card V)), (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) (h+4) ∧
      (∑ i, (rows i).length) ≤ 2 * ∑ j, (out j).length ∧
      (∑ j, (out j).length) ≤ (∑ i, (rows i).length) ∧
      (∀ j, q * (out j).length ≤ 4*M) ∧
      ∀ z, Fintype.card V * (occurrences (fun i => (out i).toFinset) z).card ≤ 4*M := by
  obtain ⟨s,count,heavy⟩ := slots rows hp fit
  let e := s.orderEmbOfFin rfl
  let f := Fintype.equivFin V
  let part := rows ∘ e
  have nd (i) := ss (e i)
  have ok : HalfBridgeFree (Before part) (h+4) := fun _ small b early =>
    free small (b.mapPaths e e.injective (fun _ _ _ step => step)) (e.strictMono early)
  let out (i : Fin s.card) := (part i).map f
  have eq : (∑ i ∈ s, (rows i).length) = ∑ j, (out j).length := by
    conv_lhs => rw [← s.map_orderEmbOfFin_univ rfl,sum_map]
    simp only [out,List.length_map]
    rfl
  refine ⟨s.card,count,out,fun i => (nd i).map f.injective,
    localOrderAdmissible_map_vertex_embedding (half := true) (k := h+4) part nd f.toEmbedding ok,
    eq ▸ heavy,?_,?_,?_⟩
  · rw [← eq]
    exact sum_le_sum_of_subset (subset_univ _)
  · intro i
    simp only [out,List.length_map]
    exact (Nat.mul_le_mul_right _ count).trans (len (e i))
  intro z
  refine (Nat.mul_le_mul_left _ (card_le_card_of_injOn e ?_ e.injective.injOn)).trans (cap (f.symm z))
  intro i hit
  obtain ⟨a,on,rfl⟩ := List.mem_map.mp (show z ∈ (part i).map f from
    List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (out i).toFinset)).mp hit))
  rw [f.symm_apply_apply]
  exact mem_occurrences.mpr (List.mem_toFinset.mpr on)

end OnlineReachabilityPreservers.TerminalNine
