import OnlineReachabilityPreservers.HalfSixAdaptiveCutSelection
import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Among at most twice the permitted number of labels, one of two
parts within budget contains at least half the weight. -/
private theorem exists_half_weight_within_budget {V : Type*} [DecidableEq V] (used : Finset V)
    (weight : V → ℕ) {n : ℕ} (count : used.card ≤ 2*n) :
    ∃ A ⊆ used, A.card ≤ n ∧ (∑ v ∈ used, weight v) ≤ 2*(∑ v ∈ A, weight v) := by
  by_cases small : used.card ≤ n
  · exact ⟨used, Subset.rfl, small, by omega⟩
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq (show n ≤ used.card by omega)
  let B := used \ A
  have bSub : B ⊆ used := sdiff_subset
  have sizeB : B.card ≤ n := by
    have sizeDiff := card_sdiff_of_subset sub
    change B.card = used.card - A.card at sizeDiff
    omega
  have mass := sum_sdiff sub (f := weight)
  change (∑ v ∈ B, weight v) + (∑ v ∈ A, weight v) = ∑ v ∈ used, weight v at mass
  by_cases better : (∑ v ∈ B, weight v) ≤ ∑ v ∈ A, weight v
  · exact ⟨A, sub, size.le, by omega⟩
  · exact ⟨B, bSub, sizeB, by omega⟩

set_option maxHeartbeats 600000 in
/-- Unchanged mass and the two upper caps suffice within twice the
vertex budget. Keep one of two fitting sets, peel with exact integer
charges, then repeat a fitting positive block. -/
theorem regularization_list_frozen_of_twice_vertex_support {W : Type*} [LinearOrder W]
    {n p k : ℕ} {half : Bool} (pieces : Fin p → List W) (simple : ∀ i, (pieces i).Nodup)
    (safe : localOrderAdmissible half k pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (pieces i).length) (long : p ≤ ∑ i, (pieces i).length)
    (lengthCap : ∀ i, (pieces i).length ≤ 4*(∑ j, (pieces j).length)/p)
    (degreeCap : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*(∑ j, (pieces j).length)/n)
    (labels : (univ.biUnion fun i => (pieces i).toFinset).card ≤ 2*n) :
    let M := ∑ i, (pieces i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let used : Finset W := univ.biUnion fun i => (pieces i).toFinset
  let B : Finset (Fin p) := univ
  let keep := restrictListPaths pieces used B
  let M := ∑ i, (pieces i).length
  have keepSimple (i : B) : (keep i).Nodup := restrictListPath_nodup (simple i.val) used
  have keepSafe : localOrderAdmissible half k keep := by
    cases half
    · exact restrictListPaths_fullFree simple safe used B
    · exact restrictListPaths_halfFree simple safe used B
  have rowSize (i : B) : (keep i).length = (pieces i.val).length := by
    rw [show (keep i).length = ((pieces i.val).toFinset ∩ used).card from
      restrictListPath_length (simple i.val) used]
    have sub : (pieces i.val).toFinset ⊆ used := fun v on =>
      mem_biUnion.mpr ⟨i.val, mem_univ _, on⟩
    rw [inter_eq_left.mpr sub, List.toFinset_card_of_nodup (simple i.val)]
  have keepMass : (∑ i, (keep i).length) = M := by
    calc
      _ = ∑ i : B, (pieces i.val).length := sum_congr rfl fun i _ => rowSize i
      _ = ∑ i ∈ B, (pieces i).length := B.sum_coe_sort (fun i => (pieces i).length)
      _ = M := rfl
  have keepLength (i : B) : (keep i).length ≤ 4*M/p := (rowSize i).le.trans (lengthCap i.val)
  have keepDegree (v : used) :
      (occurrences (fun i => (keep i).toFinset) v).card ≤ 4*M/n := by
    change (occurrences (fun i => (restrictListPaths pieces used B i).toFinset) v).card ≤ _
    rw [show (fun i => (restrictListPaths pieces used B i).toFinset) =
        rectanglePaths (fun i => (pieces i).toFinset) used B from
      funext (restrictListPaths_toFinset pieces used B)]
    exact (rectanglePaths_degree_le (fun i => (pieces i).toFinset) used B v).trans (degreeCap v.val)
  let weight (v : used) := (occurrences (fun i => (keep i).toFinset) v).card
  have whole : (∑ v, weight v) = M := by
    rw [show (∑ v, weight v) = ∑ i, (keep i).toFinset.card from sum_occurrences _, ← keepMass]
    exact sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (keepSimple i))
  have fit : (univ : Finset used).card ≤ 2*n := by simpa only [card_univ, Fintype.card_coe] using labels
  obtain ⟨A, _, fits, enough⟩ := exists_half_weight_within_budget univ weight fit
  rw [whole] at enough
  have equal : (∑ v ∈ A, weight v) = ∑ i, ((keep i).toFinset ∩ A).card := by
    calc
      _ = ∑ i : (univ : Finset B), (rectanglePaths (fun j => (keep j).toFinset) A univ i).card :=
        (rectanglePaths_univ_rows_mass (fun i => (keep i).toFinset) A).symm
      _ = ∑ i : (univ : Finset B), ((keep i.val).toFinset ∩ A).card := by
        refine sum_congr rfl (fun i _ => ?_)
        calc
          _ = (restrictListPaths keep A (univ : Finset B) i).toFinset.card :=
            congrArg Finset.card (restrictListPaths_toFinset keep A (univ : Finset B) i).symm
          _ = (restrictListPaths keep A (univ : Finset B) i).length :=
            List.toFinset_card_of_nodup (restrictListPath_nodup (keepSimple i.val) A)
          _ = _ := restrictListPath_length (keepSimple i.val) A
      _ = _ := (univ : Finset B).sum_coe_sort (fun i => ((keep i).toFinset ∩ A).card)
  have pSize : (univ : Finset B).card = p := by simp [B]
  have less {q a : ℕ} (fit : a ≤ q) : 4 * (((M-1)/(4*q))*a) ≤ M-1 := calc
    _ ≤ 4 * (((M-1)/(4*q))*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fit)
    _ = ((M-1)/(4*q))*(4*q) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
  have first := less fits
  have second := less pSize.le
  rw [equal] at enough
  have margin : ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*(univ : Finset B).card <
      ∑ i, ((keep i).toFinset ∩ A).card := by
    have pos : 0 < M := hn.trans_le dense
    omega
  exact regularization_list_frozen_of_positive_rounded_capped_rectangle keep keepSimple keepSafe
    hn hp dense long keepLength keepDegree keepMass.le A univ fits pSize.le margin


/-- At the original width, the supplemental charge alone is less than
half the vertex budget, even before taking the uncovered-window minimum. -/
theorem twice_supplementalDegreeCutBudget_lt {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (hn : 0 < n) (seed : Fin n → Finset ℕ)
    (A : Finset (Fin n)) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    2*(∑ v ∈ A, supplementalDegreeCutBudget (seed v)
      (occurrences (fun i => (paths i).toFinset) v).card D) < n := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let degree (v : Fin n) := (occurrences (fun i => (paths i).toFinset) v).card
  let spend (v : Fin n) := supplementalDegreeCutBudget (seed v) (degree v) D
  have caps (v : Fin n) : (D+1)*spend v ≤ 2*degree v := calc
    _ ≤ (D+1)*(2*(degree v/(D+1))) :=
      Nat.mul_le_mul_left _ (min_le_left _ _)
    _ = 2*(degree v/(D+1)*(D+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have total : (∑ v ∈ A, degree v) ≤ M := calc
    _ ≤ ∑ v, degree v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp only [degree, M, sum_occurrences, List.toFinset_card_of_nodup (simple _)]
  have spent : (D+1)*(∑ v ∈ A, spend v) ≤ 2*M := calc
    _ = ∑ v ∈ A, (D+1)*spend v := mul_sum ..
    _ ≤ ∑ v ∈ A, 2*degree v := sum_le_sum fun v _ => caps v
    _ = 2*(∑ v ∈ A, degree v) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ total
  have floor : 4*M < n*(D+1) := Nat.lt_mul_div_succ _ hn
  change 2*(∑ v ∈ A, spend v) < n
  apply Nat.lt_of_mul_lt_mul_left (a := D+1)
  calc
    _ = 2*((D+1)*(∑ v ∈ A, spend v)) := by ring
    _ ≤ 2*(2*M) := Nat.mul_le_mul_left _ spent
    _ < (D+1)*n := by rw [Nat.mul_comm (D+1), show 2*(2*M) = 4*M by ring]; exact floor

set_option maxHeartbeats 600000 in
/-- With original length caps and a seed charge of at most half the
vertex budget, finish the cuts and then clip the occupied copies. -/
theorem regularization_list_frozen_half_six_of_half_budget_seeds {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length) (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (seed allowed : Fin n → Finset ℕ) (seedAllowed : ∀ v, seed v ⊆ allowed v)
    (covers : let D := 4*(∑ i, (paths i).length)/n
      ∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (allowed v) (Ioc r (r + D)))
    (safe : HalfSixTerminalSeedBoundariesSafe paths seed allowed)
    (seedBudget : let used := univ.biUnion fun i => (paths i).toFinset
      2*(∑ v ∈ used, (seed v).card) ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4*(∑ i, (paths i).length)/n
  let used := univ.biUnion fun i => (paths i).toFinset
  have budget : used.card + ∑ v ∈ used, ((seed v).card +
      supplementalDegreeCutBudget (seed v) (occurrences (fun i => (paths i).toFinset) v).card D) ≤ 2*n := by
    rw [sum_add_distrib]
    have active : used.card ≤ n := by simpa using card_le_univ used
    have supplemental := twice_supplementalDegreeCutBudget_lt paths simple hn seed used
    change 2*(∑ v ∈ used, supplementalDegreeCutBudget (seed v)
      (occurrences (fun i => (paths i).toFinset) v).card D) < n at supplemental
    change 2*(∑ v ∈ used, (seed v).card) ≤ n at seedBudget
    omega
  obtain ⟨cuts, spacing, guard, support⟩ :=
    exists_safe_degree_cuts_within_budget D (2*n) seed allowed seedAllowed covers safe budget
  let copies := cutListVertexPaths paths cuts
  have copiedSimple (i) : (copies i).Nodup := (simple i).map (fun _ _ eq => congrArg Prod.fst eq)
  have length (i) : (copies i).length = (paths i).length := List.length_map _
  have mass : (∑ i, (copies i).length) = ∑ i, (paths i).length := sum_congr rfl fun i _ => length i
  have cappedLength : ∀ i, (copies i).length ≤ 4*(∑ j, (copies j).length)/p := by
    intro i
    rw [length i, mass]
    exact lengthCap i
  have cappedDegree : ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤
      4*(∑ j, (copies j).length)/n := by
    intro v
    rw [mass]
    exact cutListVertexPaths_degree_le paths cuts D spacing v
  let : LinearOrder (Fin n × ℕ) := inferInstanceAs (LinearOrder (Fin n ×ₗ ℕ))
  have kept := regularization_list_frozen_of_twice_vertex_support (half := true) (k := 6) (n := n) (p := p) copies copiedSimple
    (cutListVertexPaths_halfFree_six_of_terminal_boundaries simple free (fun {_ _ _ _} => unique) cuts guard)
    hn hp (mass.symm ▸ dense) (mass.symm ▸ long) cappedLength cappedDegree
    ((cutListVertexPaths_support_le paths cuts).trans support)
  simpa [mass, localOrderAdmissible] using kept

/-- The same seed charge suffices for distinct nonempty paths. -/
theorem regularization_literal_frozen_half_six_of_half_budget_seeds {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (seed allowed : Fin n → Finset ℕ) (seedAllowed : ∀ v, seed v ⊆ allowed v)
    (covers : let D := 4*(∑ i, (paths i).length)/n
      ∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (allowed v) (Ioc r (r + D)))
    (safe : HalfSixTerminalSeedBoundariesSafe paths seed allowed)
    (seedBudget : let used := univ.biUnion fun i => (paths i).toFinset
      2*(∑ v ∈ used, (seed v).card) ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,injective,nonempty,simple,safeRows,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_half_budget_seeds paths (fun i => (valid i).2)
        free (fun {_ _ _ _} => unique) hn hp dense long lengthCap
        seed allowed seedAllowed covers safe seedBudget)
  exact ⟨v,vFit,q,qFit,rows,injective,fun i => ⟨nonempty i,simple i⟩,safeRows,retained,upper,caps⟩

end OnlineReachabilityPreservers
