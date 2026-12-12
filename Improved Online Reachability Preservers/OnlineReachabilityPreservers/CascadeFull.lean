import OnlineReachabilityPreservers.CascadeTrim
import OnlineReachabilityPreservers.OutputAverageShortCleaning
import OnlineReachabilityPreservers.SpanFourteen

/-! For every fixed full cutoff the output-average cleaning loss is
independent of the two budgets. The benchmark is the full input mass.
This does not compare it to the half maximum printed in Lemma 39. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset Cascade
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ}

/-- The high-cutoff loss grows as a degree-six polynomial in ⌊(k−12)/2⌋. -/
def fullFixedCutoffLoss (k : ℕ) :=
  if k ≤ 6 then 392 else if k ≤ 14 then 34685190144 else 64*Cascade.loss ((k-12)/2)

/-- Arbitrary ordered lists of distinct vertices, with indexed paths
and positive total mass. No acyclicity is assumed or concluded. -/
theorem regularization_list_output_average_full_fixed_cutoff
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ fullFixedCutoffLoss k*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change Output n p k M (fullFixedCutoffLoss k)
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  unfold fullFixedCutoffLoss
  split
  · rename_i short
    by_cases low : M ≤ max n p
    · exact Cascade.linear hn hp positive (by decide)
        (low.trans (Nat.le_mul_of_pos_left _ (by decide)))
    exact regularization_list_output_average_small_cutoffs rows ss false free short hn hp
      ((le_max_left ..).trans (le_of_not_ge low)) ((le_max_right ..).trans (le_of_not_ge low))
  split
  · exact regularization_list_output_average_full_seven_to_fourteen_constant
      (by omega) (by omega) rows ss free positive
  let r := (k-12)/2
  have lo : 2*r+12 ≤ k := by unfold r; omega
  have hi : k ≤ 2*r+13 := by unfold r; omega
  by_cases low : M ≤ 64*max n p
  · have c : 0 < cost r := lt_of_lt_of_le (by decide) (cost_min _)
    have factor : 0 < Cascade.loss r := by unfold Cascade.loss; positivity
    exact (Cascade.linear (k := k) hn hp positive (by decide) low).weaken
      (Nat.le_mul_of_pos_right _ factor)
  obtain ⟨kept,sub,mass,cycle⟩ := Detour.eliminate_cycles rows ss (by decide : 0 < 2)
    (fun _ le => free (by omega))
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := kept) (half := false) ss sub free
  have one := cycle.unique (by decide) (fun _ le => ok (by omega))
  have lower : M ≤ 64*∑ i, (kept i).length := mass
  have room : max n p ≤ ∑ i, (kept i).length := by omega
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  exact (Cascade.trim kept nd ⟨one,cycle,ok,by omega⟩ lo hi hn hp
    ((le_max_left ..).trans room) ((le_max_right ..).trans room)).lift upper lower

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_full_fixed_cutoff
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → BridgeFree (Before other) k →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
        M ≤ fullFixedCutoffLoss k*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p k false hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_full_fixed_cutoff
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_full_fixed_cutoff (two : 2 ≤ k)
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
        M ≤ (18*fullFixedCutoffLoss k)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) false hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := k)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by omega) hn hp dense
      (fun _ => regularization_list_output_average_full_fixed_cutoff
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
