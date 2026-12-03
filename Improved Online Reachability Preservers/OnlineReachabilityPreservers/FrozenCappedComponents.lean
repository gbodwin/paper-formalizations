import OnlineReachabilityPreservers.CommonPartitionCleaning
import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin

namespace OnlineReachabilityPreservers

open Finset

/-- If every incidence belongs to a common row and vertex part, the total
rounded charge pays for all parts at once. When it is strictly below the
mass, some fitting part supplies an original-average witness. -/
theorem regularization_list_frozen_of_capped_components {I V C : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] [DecidableEq C] [Fintype C]
    {n p M k : ℕ} {half : Bool}
    (pieces : I → List V) (rowPart : I → C) (vertexPart : V → C)
    (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half k pieces)
    (consistent : ∀ i v, v ∈ pieces i → rowPart i = vertexPart v)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (lengthCap : ∀ i, (pieces i).length ≤ 4*M/p)
    (degreeCap : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (vertexFit : ∀ c, ((activeListVertices pieces).filter (fun v => vertexPart v = c)).card ≤ n)
    (rowFit : ∀ c, ((activeListIndices pieces).filter (fun i => rowPart i = c)).card ≤ p)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (aggregate : ((M-1)/(4*n))*(activeListVertices pieces).card +
      ((M-1)/(4*p))*(activeListIndices pieces).card < ∑ i, (pieces i).length) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let A c := (activeListVertices pieces).filter (fun v => vertexPart v = c)
  let B c := (activeListIndices pieces).filter (fun i => rowPart i = c)
  let a := (M-1)/(4*n)
  let b := (M-1)/(4*p)
  have amass : (∑ c, (A c).card) = (activeListVertices pieces).card := by
    simp only [A, Finset.card_eq_sum_ones, Finset.sum_fiberwise]
  have bmass : (∑ c, (B c).card) = (activeListIndices pieces).card := by
    simp only [B, Finset.card_eq_sum_ones, Finset.sum_fiberwise]
  have contained (c : C) (i : I) (hi : i ∈ B c) : (pieces i).toFinset ⊆ A c := by
    intro v hv
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hv⟩,?_⟩
    exact (consistent i v (List.mem_toFinset.mp hv)).symm.trans (mem_filter.mp hi).2
  have localMass c : (∑ i ∈ B c, ((pieces i).toFinset ∩ A c).card) =
      ∑ i ∈ B c, (pieces i).length := by
    exact sum_congr rfl fun i hi => by
      rw [inter_eq_left.mpr (contained c i hi), List.toFinset_card_of_nodup (simple i)]
  have total : (∑ c, ∑ i ∈ B c, ((pieces i).toFinset ∩ A c).card) =
      ∑ i, (pieces i).length := by
    calc
      _ = ∑ c, ∑ i ∈ B c, (pieces i).length := sum_congr rfl fun c _ => localMass c
      _ = ∑ i ∈ activeListIndices pieces, (pieces i).length := by
        simp only [B,Finset.sum_fiberwise]
      _ = _ := ?_
    rw [activeListIndices]
    apply sum_filter_of_ne
    intro i _ h
    exact List.ne_nil_of_length_pos (Nat.pos_of_ne_zero h)
  have existsMargin : ∃ c, a*(A c).card + b*(B c).card <
      ∑ i ∈ B c, ((pieces i).toFinset ∩ A c).card := by
    by_contra! noMargin
    have h := sum_le_sum (fun c (_ : c ∈ (univ : Finset C)) => noMargin c)
    rw [total,sum_add_distrib,←mul_sum,←mul_sum,amass,bmass] at h
    exact aggregate.not_ge h
  obtain ⟨c,margin⟩ := existsMargin
  exact regularization_list_frozen_of_positive_rounded_capped_rectangle pieces simple allowed
    hn hp dense long lengthCap degreeCap upper (A c) (B c) (vertexFit c) (rowFit c) margin

/-- For two shared partitions, one fitting block has positive rounded peeling
margin when the total occupied copy counts are at most twice the budgets. -/
theorem regularization_list_frozen_by_partition_components {A B : Type*}
    [LinearOrder A] [Fintype A] [LinearOrder B] [Fintype B]
    {half : Bool} {k n p M : ℕ} (paths : Fin p → List (Fin n))
    (pathPart : Fin p → A) (vertexPart : Fin n → B)
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertices : (∑ v, ((occurrences (fun i => (paths i).toFinset) v).image pathPart).card) ≤ 2*n)
    (families : (∑ i, ((paths i).toFinset.image vertexPart).card) ≤ 2*p)
    (lengthCap : ∀ j, (partitionListPaths paths vertexPart j).length ≤ 4*M/p)
    (degreeCap : ∀ v a, ((occurrences (fun i => (paths i).toFinset) v).filter
      (fun i => pathPart i = a)).card ≤ 4*M/n)
    (mass : (∑ i, (paths i).length) = M) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let pieces := partitionListIncidences paths pathPart vertexPart
  let rowKey (j : Fin p ×ₗ B) := (pathPart (ofLex j).1,(ofLex j).2)
  let vertexKey (w : Fin n ×ₗ A) := ((ofLex w).2,vertexPart (ofLex w).1)
  have rowMass : (∑ j, (pieces j).length) = M :=
    (partitionListIncidences_mass paths pathPart vertexPart simple).trans mass
  refine regularization_list_frozen_of_capped_components pieces rowKey vertexKey
    (partitionListIncidences_simple paths pathPart vertexPart simple)
    (partitionListIncidences_admissible paths pathPart vertexPart simple allowed)
    ?_ hn hp dense long ?_ ?_ ?_ ?_ rowMass.le ?_
  · intro j w hw
    simp only [pieces, partitionListIncidences, partitionListPaths, partitionListVertices,
      List.mem_filter, List.mem_map, decide_eq_true_eq] at hw
    obtain ⟨⟨v,_,rfl⟩,part⟩ := hw
    exact Prod.ext rfl part.symm
  · intro j
    simpa only [pieces, partitionListIncidences_length] using lengthCap j
  · intro w
    simpa only [pieces, partitionListIncidences_degree] using degreeCap (ofLex w).1 (ofLex w).2
  · intro c
    suffices (Finset.filter (fun v => vertexKey v = c) (activeListVertices pieces)).card ≤
        (univ : Finset (Fin n)).card by simpa only [card_univ, Fintype.card_fin] using this
    apply card_le_card_of_injOn (fun w => (ofLex w).1) (by simp [Set.MapsTo])
    intro x hx y hy same
    have firstX := congrArg Prod.fst (mem_filter.mp hx).2
    have firstY := congrArg Prod.fst (mem_filter.mp hy).2
    exact ofLex.injective (Prod.ext same (firstX.trans firstY.symm))
  · intro c
    suffices (Finset.filter (fun i => rowKey i = c) (activeListIndices pieces)).card ≤
        (univ : Finset (Fin p)).card by simpa only [card_univ, Fintype.card_fin] using this
    apply card_le_card_of_injOn (fun j => (ofLex j).1) (by simp [Set.MapsTo])
    intro x hx y hy same
    have lastX := congrArg Prod.snd (mem_filter.mp hx).2
    have lastY := congrArg Prod.snd (mem_filter.mp hy).2
    exact ofLex.injective (Prod.ext same (lastX.trans lastY.symm))
  · have charge (s w : ℕ) (fits : s ≤ 2*w) :
        2*((M-1)/(4*w)*s) ≤ M-1 := calc
      _ ≤ 2*((M-1)/(4*w)*(2*w)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fits)
      _ = ((M-1)/(4*w))*(4*w) := by ring
      _ ≤ M-1 := Nat.div_mul_le_self _ _
    have vfit : (activeListVertices pieces).card ≤ 2*n := by
      simpa only [pieces, partition_activeVertices_card] using vertices
    have pfit : (activeListIndices pieces).card ≤ 2*p := by
      simpa only [pieces, partition_activeIndices_card] using families
    have vCost := charge _ _ vfit
    have pCost := charge _ _ pfit
    rw [rowMass]
    omega

/-- Distinct nonempty original rows also give a distinct nonempty witness
from the two shared partitions, for either bridge mode at cutoff at least two. -/
theorem regularization_list_frozen_distinct_by_partition_components {A B : Type*}
    [LinearOrder A] [Fintype A] [LinearOrder B] [Fintype B]
    {half : Bool} {k n p : ℕ} (paths : Fin p → List (Fin n))
    (pathPart : Fin p → A) (vertexPart : Fin n → B)
    (distinct : Function.Injective paths) (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (vertices : (∑ v, ((occurrences (fun i => (paths i).toFinset) v).image pathPart).card) ≤ 2*n)
    (families : (∑ i, ((paths i).toFinset.image vertexPart).card) ≤ 2*p)
    (lengthCap : ∀ j, (partitionListPaths paths vertexPart j).length ≤ 4*(∑ i, (paths i).length)/p)
    (degreeCap : ∀ v a, ((occurrences (fun i => (paths i).toFinset) v).filter
      (fun i => pathPart i = a)).card ≤ 4*(∑ i, (paths i).length)/n) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (retention := 8) paths distinct (fun i => (valid i).1)
    (fun i => (valid i).2) allowed two hn hp dense (by decide) fun long =>
      regularization_list_frozen_by_partition_components paths pathPart vertexPart
        (fun i => (valid i).2) allowed hn hp dense long vertices families lengthCap degreeCap rfl

end OnlineReachabilityPreservers
