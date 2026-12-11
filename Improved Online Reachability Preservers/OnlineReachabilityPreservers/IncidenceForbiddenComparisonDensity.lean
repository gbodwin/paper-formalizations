import OnlineReachabilityPreservers.IncidenceInsertionObstructions
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Forbidden forward comparisons at exact row-family maxima. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

/-- The embedding lists any subset of labels in rank order. An edge means the
comparison from the earlier rank to the later rank is permitted. -/
def permittedRowComparisonGraph {m n p : ℕ} (half : Bool) (k : ℕ)
    (rows : Fin p → List (Fin n)) (i : Fin p) (label : Fin m ↪ Fin n) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ¬ forbiddenAddedComparison half k rows i (label (min a b)) (label (max a b))
  symm := ⟨fun a b adjacent => by simpa only [ne_comm,min_comm,max_comm] using adjacent⟩
  loopless := ⟨fun a edge => edge.1 rfl⟩

private theorem permittedRowComparisonGraph_cliqueFree_of_length_bound {m n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (i : Fin p) (label : Fin m ↪ Fin n)
    (simple : ∀ j, (rows j).Nodup)
    (lengthBound : ∀ updated : Fin p → List (Fin n), (∀ j, j≠i → updated j=rows j) →
      (∀ j, (updated j).Nodup) → (∀ u v, Before updated i u v → ¬ forbiddenAddedComparison half k rows i u v) →
      (updated i).length ≤ (rows i).length) :
    (permittedRowComparisonGraph half k rows i label).CliqueFree ((rows i).length+1) := by
  intro C large
  let ranks := C.sort
  let sequence := ranks.map label
  let updated := Function.update rows i sequence
  have atI : updated i = sequence := Function.update_self _ _ _
  have same (j : Fin p) (different : j≠i) : updated j = rows j := Function.update_of_ne different _ _
  have updatedSimple (j : Fin p) : (updated j).Nodup := by
    by_cases equal : j=i
    · subst j
      rw [atI]
      exact (Finset.sort_nodup _ _).map label.injective
    · rw [same j equal]
      exact simple j
  have comparisons (u v : Fin n) (step : Before updated i u v) :
      ¬ forbiddenAddedComparison half k rows i u v := by
    have native : Before (fun _ : Unit => sequence) () u v := by
      simpa only [SourceAudit.BeforeIn,atI] using step
    have uIndex : sequence.idxOf u < ranks.length := by
      simpa only [sequence,List.length_map] using List.idxOf_lt_length_of_mem native.1
    have vIndex : sequence.idxOf v < ranks.length := by
      simpa only [sequence,List.length_map] using List.idxOf_lt_length_of_mem native.2.1
    let a := ranks[sequence.idxOf u]
    let b := ranks[sequence.idxOf v]
    have eqa : label a = u := by
      have got := List.getElem_idxOf (List.idxOf_lt_length_of_mem native.1)
      simpa only [sequence,List.getElem_map,a] using got
    have eqb : label b = v := by
      have got := List.getElem_idxOf (List.idxOf_lt_length_of_mem native.2.1)
      simpa only [sequence,List.getElem_map,b] using got
    have aOn : a ∈ C := (Finset.mem_sort _).mp (List.getElem_mem _)
    have bOn : b ∈ C := (Finset.mem_sort _).mp (List.getElem_mem _)
    have leRanks : a ≤ b := List.pairwise_iff_getElem.mp (Finset.pairwise_sort C _)
      (sequence.idxOf u) (sequence.idxOf v) uIndex vIndex native.2.2
    have different : a ≠ b := fun equal => listBefore_ne step (eqa.symm.trans ((congrArg label equal).trans eqb))
    have edge := large.isClique aOn bOn different
    change a ≠ b ∧ ¬ forbiddenAddedComparison half k rows i (label (min a b)) (label (max a b)) at edge
    simpa only [min_eq_left leRanks,max_eq_right leRanks,eqa,eqb] using edge.2
  have bound := lengthBound updated same updatedSimple comparisons
  rw [atI,show sequence.length=C.card from by simp [sequence,ranks],large.card_eq] at bound
  omega

/-- For an indexed maximum the graph of permitted forward comparisons
in any label order has clique number at most the row length. -/
theorem indexed_maximum_permitted_comparisons_cliqueFree {m n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (i : Fin p) (label : Fin m ↪ Fin n)
    (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) ≤ ∑ j, (rows j).length) :
    (permittedRowComparisonGraph half k rows i label).CliqueFree ((rows i).length+1) :=
  permittedRowComparisonGraph_cliqueFree_of_length_bound i label simple
    (fun _ => indexed_maximum_row_longest_of_permitted_comparisons i free maximum)

/-- The clique bound holds for a distinct nonempty maximum when the
cutoff excludes parallel comparisons. -/
theorem literal_maximum_permitted_comparisons_cliqueFree {m n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (i : Fin p) (label : Fin m ↪ Fin n)
    (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (nonempty : ∀ j, rows j ≠ []) (distinct : Function.Injective rows) (two : 2 ≤ k)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → (∀ j, other j ≠ []) →
      Function.Injective other → localOrderAdmissible half k other →
      (∑ j, (other j).length) ≤ ∑ j, (rows j).length) :
    (permittedRowComparisonGraph half k rows i label).CliqueFree ((rows i).length+1) :=
  permittedRowComparisonGraph_cliqueFree_of_length_bound i label simple
    (fun _ => literal_maximum_row_longest_of_permitted_comparisons i free nonempty distinct two maximum)

/-- The forward pairs forbidden in the specified order, stored as
unordered pairs of distinct ranks. -/
noncomputable def forbiddenForwardPairs {m n p : ℕ} (half : Bool) (k : ℕ)
    (rows : Fin p → List (Fin n)) (i : Fin p) (label : Fin m ↪ Fin n) : Finset (Sym2 (Fin m)) := by
  classical
  exact ((permittedRowComparisonGraph half k rows i label)ᶜ).edgeFinset

/-- For two ranks in increasing order, membership is precisely the
forbidden comparison from the earlier label to the later label. -/
theorem mem_forbiddenForwardPairs {m n p k : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
    (i : Fin p) (label : Fin m ↪ Fin n) {a b : Fin m} (earlier : a < b) :
    s(a,b) ∈ forbiddenForwardPairs half k rows i label ↔
      forbiddenAddedComparison half k rows i (label a) (label b) := by
  classical
  have member : s(a,b) ∈ ((permittedRowComparisonGraph half k rows i label)ᶜ).edgeSet ↔
      forbiddenAddedComparison half k rows i (label a) (label b) := by
    simp only [mem_edgeSet,compl_adj,permittedRowComparisonGraph,min_eq_left earlier.le,max_eq_right earlier.le]
    have different : a ≠ b := earlier.ne
    tauto
  exact (SimpleGraph.mem_edgeFinset (G := (permittedRowComparisonGraph half k rows i label)ᶜ)).trans member

/-- Turán's bound gives a lower bound on the number of forbidden forward
pairs in the chosen label order, expressed by the complementary edges. -/
theorem forbidden_forward_comparisons_lower {m n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (i : Fin p) (label : Fin m ↪ Fin n)
    (free : (permittedRowComparisonGraph half k rows i label).CliqueFree ((rows i).length+1)) :
    m.choose 2 ≤ (forbiddenForwardPairs half k rows i label).card +
      turanNumber m (rows i).length := by
  classical
  let G := permittedRowComparisonGraph half k rows i label
  have edges : G.edgeFinset.card + Gᶜ.edgeFinset.card = m.choose 2 := by
    have separate : Disjoint G.edgeFinset Gᶜ.edgeFinset := disjoint_edgeFinset.mpr disjoint_compl_right
    calc
      _ = (G.edgeFinset ∪ Gᶜ.edgeFinset).card := (Finset.card_union_of_disjoint separate).symm
      _ = (⊤ : SimpleGraph (Fin m)).edgeFinset.card := by
        congr 1
        ext e
        simp only [Finset.mem_union,mem_edgeFinset,← Set.mem_union,← edgeSet_sup,sup_compl_eq_top]
      _ = _ := by simp only [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have bound : G.edgeFinset.card ≤ turanNumber m (rows i).length := by
    simpa only [Fintype.card_fin] using free.card_edgeFinset_le
  change m.choose 2 ≤ Gᶜ.edgeFinset.card + turanNumber m (rows i).length
  omega
/-- For a positive row length `ℓ` and an ordered subset of size `m`,
the forbidden-pair count `B` satisfies `m² ≤ ℓ*m + 2*ℓ*B`. -/
theorem forbidden_forward_comparisons_quadratic {m n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (i : Fin p) (label : Fin m ↪ Fin n)
    (positive : 0 < (rows i).length)
    (free : (permittedRowComparisonGraph half k rows i label).CliqueFree ((rows i).length+1)) :
    m^2 ≤ (rows i).length*m + 2*(rows i).length*(forbiddenForwardPairs half k rows i label).card := by
  let l := (rows i).length
  let b := (forbiddenForwardPairs half k rows i label).card
  let t := turanNumber m l
  have complete : 2*m.choose 2 + m = m^2 := by
    have twice : 2*m.choose 2 = m*(m-1) := by
      rw [Nat.choose_two_right,mul_comm 2,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
    rw [twice]
    cases m with
    | zero => simp
    | succ m =>
      simp
      ring
  have bound : m.choose 2 ≤ b+t := forbidden_forward_comparisons_lower i label free
  have scaled : l*m^2 ≤ 2*l*b + 2*l*t + l*m := by
    rw [← complete]
    calc
      l*(2*m.choose 2 + m) = 2*l*m.choose 2 + l*m := by ring
      _ ≤ 2*l*(b+t) + l*m := Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _
      _ = _ := by ring
  have capacity : 2*l*t ≤ (l-1)*m^2 := mul_turanNumber_le
  have predecessor : l-1+1=l := by omega
  have expanded : l*m^2 = (l-1)*m^2 + m^2 := by
    exact (congrArg (fun x => x*m^2) predecessor).symm.trans (by ring)
  change m^2 ≤ l*m + 2*l*b
  omega

end OnlineReachabilityPreservers
