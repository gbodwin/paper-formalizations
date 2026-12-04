import OnlineReachabilityPreservers.HalfFiveReciprocalDegreeTwoCleaning
import OnlineReachabilityPreservers.HalfFivePartnerForestRepair
import OnlineReachabilityPreservers.FrozenHalfFourConflicts

/-! Repair small opposite cohorts by deleting occupied cells. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical

section SetFamily

variable {W : Type*} [DecidableEq W]

/-- Sets all of whose elements are retained. -/
private def containedSets (family : Finset (Finset W)) (retained : Finset W) : Finset (Finset W) :=
  family.filter (fun edge => edge ⊆ retained)

/-- Retained sets containing this element. -/
private def containedDegree (family : Finset (Finset W)) (retained : Finset W) (x : W) : ℕ :=
  ((containedSets family retained).filter (fun edge => x ∈ edge)).card

private theorem containedSets_erase (family : Finset (Finset W)) (retained : Finset W) (x : W) :
    containedSets family (retained.erase x) = (containedSets family retained).filter (fun edge => x ∉ edge) := by
  ext e
  simp only [containedSets,mem_filter]
  constructor
  · rintro ⟨on,support⟩
    exact ⟨⟨on,support.trans (erase_subset ..)⟩,fun hx => (mem_erase.mp (support hx)).1 rfl⟩
  · rintro ⟨⟨on,support⟩,absent⟩
    exact ⟨on,fun y hy => mem_erase.mpr ⟨fun eq => absent (eq ▸ hy),support hy⟩⟩

private theorem exists_subset_with_low_containedDegree (family : Finset (Finset W)) (retained : Finset W)
    (threshold : ℕ) :
    ∃ kept ⊆ retained, (∀ x ∈ kept, containedDegree family kept x < threshold) ∧
      threshold * (retained.card - kept.card) + (containedSets family kept).card ≤
        (containedSets family retained).card := by
  induction retained using Finset.strongInduction with
  | H retained recurse =>
    by_cases low : ∀ x ∈ retained, containedDegree family retained x < threshold
    · exact ⟨retained,Subset.rfl,low,by simp⟩
    · push Not at low
      obtain ⟨x,on,high⟩ := low
      obtain ⟨kept,inc,degree,budget⟩ := recurse (retained.erase x) (erase_ssubset on)
      have count := card_le_card inc
      have removed := card_erase_of_mem on
      have positive := card_pos.mpr ⟨x,on⟩
      have decrease : (containedSets family (retained.erase x)).card + containedDegree family retained x =
          (containedSets family retained).card := by
        rw [containedSets_erase,containedDegree,add_comm,card_filter_add_card_filter_not]
      refine ⟨kept,inc.trans (erase_subset ..),degree,?_⟩
      have sizes : retained.card - kept.card = (retained.erase x).card - kept.card + 1 := by omega
      rw [sizes,Nat.mul_add,Nat.mul_one]
      omega

private theorem sum_containedDegrees {family : Finset (Finset W)} {retained : Finset W} {width : ℕ}
    (uniform : ∀ edge ∈ family, edge.card = width) :
    width * (containedSets family retained).card = ∑ x ∈ retained, containedDegree family retained x := by
  calc
    _ = ∑ _ ∈ containedSets family retained, width := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ = ∑ edge ∈ containedSets family retained, edge.card :=
      sum_congr rfl (fun edge he => (uniform edge (mem_filter.mp he).1).symm)
    _ = ∑ edge ∈ containedSets family retained, ∑ x ∈ retained, if x ∈ edge then 1 else 0 := by
      apply sum_congr rfl
      intro edge on
      rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun hx => ⟨(mem_filter.mp on).2 hx,hx⟩,And.right⟩
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [containedDegree,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]

/-- If the number of contained four-element sets is at most the number of
elements, three fifths of the elements can be retained with disjoint surviving sets. -/
theorem exists_large_subset_disjoint_contained_quadruples (family : Finset (Finset W))
    (retained : Finset W) (uniform : ∀ edge ∈ family, edge.card = 4)
    (sparse : (family.filter (fun edge => edge ⊆ retained)).card ≤ retained.card) :
    ∃ kept ⊆ retained,
      (∀ e ∈ family, e ⊆ kept → ∀ f ∈ family, f ⊆ kept → e ≠ f → Disjoint e f) ∧
      3 * retained.card ≤ 5 * kept.card := by
  change (containedSets family retained).card ≤ retained.card at sparse
  obtain ⟨middle,firstSub,firstDegree,firstBudget⟩ := exists_subset_with_low_containedDegree family retained 3
  obtain ⟨kept,secondSub,secondDegree,secondBudget⟩ := exists_subset_with_low_containedDegree family middle 2
  have double : 2 * (containedSets family middle).card ≤ middle.card := by
    have count := sum_containedDegrees (retained := middle) uniform
    have bound : (∑ x ∈ middle, containedDegree family middle x) ≤ 2 * middle.card := by
      calc
        _ ≤ ∑ _ ∈ middle, 2 := sum_le_sum (fun x on => Nat.le_of_lt_succ (firstDegree x on))
        _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    omega
  refine ⟨kept,secondSub.trans firstSub,?_,?_⟩
  · intro e eOn eFits f fOn fFits apart
    refine disjoint_left.mpr (fun x hx hy => ?_)
    have xOn := eFits hx
    have ee : e ∈ (containedSets family kept).filter (fun edge => x ∈ edge) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨eOn,eFits⟩,hx⟩
    have ff : f ∈ (containedSets family kept).filter (fun edge => x ∈ edge) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨fOn,fFits⟩,hy⟩
    have equal := Finset.card_le_one_iff.mp (Nat.le_of_lt_succ (secondDegree x xOn)) ee ff
    exact apart equal
  · have firstLe := card_le_card firstSub
    have secondLe := card_le_card secondSub
    omega

end SetFamily

section OppositePairs

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
local notation "Before" => SourceAudit.BeforeIn

private def commonLabels (rows : Fin p → List V) (pair : Fin p × Fin p) : Finset V :=
  (rows pair.1).toFinset ∩ (rows pair.2).toFinset

private def pairQuartet (rows : Fin p → List V) (pair : Fin p × Fin p) : Finset (Fin p × V) :=
  ({pair.1,pair.2} : Finset (Fin p)).product (commonLabels rows pair)

omit [Fintype V] in
private theorem opposite_commonLabels_at_least_two {rows : Fin p → List V} {i j : Fin p}
    (pair : (i,j) ∈ orderedOppositePairs rows) : 2 ≤ (commonLabels rows (i,j)).card := by
  obtain ⟨x,_,y,forward | backward⟩ := mem_orderedOppositePairs.mp pair
  · have sub : ({x,y} : Finset V) ⊆ commonLabels rows (i,j) := by
      intro v on
      rcases (mem_insert.mp on).imp_right mem_singleton.mp with rfl | rfl
      · exact mem_inter.mpr ⟨List.mem_toFinset.mpr forward.1.1,List.mem_toFinset.mpr forward.2.2.1⟩
      · exact mem_inter.mpr ⟨List.mem_toFinset.mpr forward.1.2.1,List.mem_toFinset.mpr forward.2.1⟩
    simpa [listBefore_ne forward.1] using card_le_card sub
  · have sub : ({x,y} : Finset V) ⊆ commonLabels rows (i,j) := by
      intro v on
      rcases (mem_insert.mp on).imp_right mem_singleton.mp with rfl | rfl
      · exact mem_inter.mpr ⟨List.mem_toFinset.mpr backward.2.2.1,List.mem_toFinset.mpr backward.1.1⟩
      · exact mem_inter.mpr ⟨List.mem_toFinset.mpr backward.2.1,List.mem_toFinset.mpr backward.1.2.1⟩
    simpa [listBefore_ne backward.1] using card_le_card sub

omit [Fintype V] in
private theorem pairQuartet_card {rows : Fin p → List V} {pair : Fin p × Fin p}
    (on : pair ∈ orderedOppositePairs rows) (short : (commonLabels rows pair).card ≤ 2) :
    (pairQuartet rows pair).card = 4 := by
  obtain ⟨x,earlier,_⟩ := mem_orderedOppositePairs.mp on
  have exactTwo : (commonLabels rows pair).card = 2 :=
    le_antisymm short (opposite_commonLabels_at_least_two on)
  simp [pairQuartet,earlier.ne,exactTwo]

private theorem oppositePartner_quartet {rows kept : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (short : ∀ pair ∈ orderedOppositePairs rows, (commonLabels rows pair).card ≤ 2)
    {i j : Fin p} {x : V} (opposite : OppositeAtVertex kept x i j) :
    ∃ e ∈ (orderedOppositePairs rows).image (pairQuartet rows),
      e ⊆ pieceIncidences kept univ ∧ (i,x) ∈ e ∧ (j,x) ∈ e ∧
      ∀ a ∈ e, a.1 = i ∨ a.1 = j := by
  have actual {r c d} (before : Before kept r c d) : Before rows r c d :=
    listBefore_of_sublist (simple r) (sub r) before
  obtain ⟨y,pair⟩ := opposite
  have live : x ∈ kept i ∧ x ∈ kept j ∧ y ∈ kept i ∧ y ∈ kept j ∧ x ≠ y := by
    rcases pair with ⟨f,b⟩ | ⟨f,b⟩
    · exact ⟨f.1,b.2.1,f.2.1,b.1,listBefore_ne f⟩
    · exact ⟨b.2.1,f.1,b.1,f.2.1,listBefore_ne f⟩
  have apart : i ≠ j := by
    intro eq
    subst j
    rcases pair with ⟨f,b⟩ | ⟨f,b⟩ <;> exact lt_asymm f.2.2 b.2.2
  let a : Fin p × Fin p := (min i j,max i j)
  have rowSet : ({a.1,a.2} : Finset (Fin p)) = {i,j} := by
    rcases le_total i j with early | late
    · simp [a,min_eq_left early,max_eq_right early]
    · simp [a,min_eq_right late,max_eq_left late,pair_comm]
  have on : a ∈ orderedOppositePairs rows := by
    have orig : OppositeAtVertex rows x i j := ⟨y,pair.imp
      (fun h => ⟨actual h.1,actual h.2⟩) (fun h => ⟨actual h.1,actual h.2⟩)⟩
    rcases lt_or_gt_of_ne apart with early | late
    · exact mem_orderedOppositePairs.mpr (by simpa only [a,min_eq_left early.le,max_eq_right early.le] using
        (show ∃ x, LaterOppositeAtVertex rows x i j from ⟨x,early,orig⟩))
    · exact mem_orderedOppositePairs.mpr (by simpa only [a,min_eq_right late.le,max_eq_left late.le] using
        (show ∃ x, LaterOppositeAtVertex rows x j i from ⟨x,late,orig.symm⟩))
  have labels : commonLabels rows a = {x,y} := by
    apply (eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      have both : v ∈ kept i ∧ v ∈ kept j := by
        rcases (mem_insert.mp hv).imp_right mem_singleton.mp with rfl | rfl
        · exact ⟨live.1,live.2.1⟩
        · exact ⟨live.2.2.1,live.2.2.2.1⟩
      have original : v ∈ (rows i).toFinset ∧ v ∈ (rows j).toFinset := ⟨List.mem_toFinset.mpr ((sub i).subset both.1),
        List.mem_toFinset.mpr ((sub j).subset both.2)⟩
      rcases le_total i j with early | late
      · simpa only [commonLabels,a,min_eq_left early,max_eq_right early,mem_inter] using original
      · simpa only [commonLabels,a,min_eq_right late,max_eq_left late,mem_inter] using original.symm
    · simpa [live.2.2.2.2] using short a on
  refine ⟨pairQuartet rows a,mem_image_of_mem _ on,?_,?_,?_,?_⟩
  · intro b hb
    unfold pairQuartet at hb
    rw [rowSet,labels] at hb
    obtain ⟨rb,xb⟩ := mem_product.mp hb
    refine mem_pieceIncidences.mpr ⟨mem_univ _,?_⟩
    rcases (mem_insert.mp rb).imp_right mem_singleton.mp with hi | hj <;>
      rcases (mem_insert.mp xb).imp_right mem_singleton.mp with hx | hy
    · exact hi.symm ▸ hx.symm ▸ live.1
    · exact hi.symm ▸ hy.symm ▸ live.2.2.1
    · exact hj.symm ▸ hx.symm ▸ live.2.1
    · exact hj.symm ▸ hy.symm ▸ live.2.2.2.1
  · simp [pairQuartet,rowSet,labels]
  · simp [pairQuartet,rowSet,labels]
  · intro b hb
    simpa only [pairQuartet,rowSet,mem_product,mem_insert,mem_singleton] using (mem_product.mp hb).1


/-- If every opposite row pair shares at most two labels, the two-stage
quadruple deletion preserves three fifths of the original mass. -/
theorem exists_partner_repair_of_small_opposite_pairs (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (short : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 2) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) := by
  let family := (orderedOppositePairs rows).image (pairQuartet rows)
  let occupied := pieceIncidences rows univ
  have uniform : ∀ e ∈ family, e.card = 4 := by
    intro e on
    obtain ⟨a,ha,rfl⟩ := mem_image.mp on
    exact pairQuartet_card ha (short a ha)
  have pairBound : (orderedOppositePairs rows).card ≤ occupied.card := by
    rw [pieceIncidences_card simple]
    calc
      _ = ∑ a ∈ orderedOppositePairs rows, 1 := by simp
      _ ≤ ∑ a ∈ orderedOppositePairs rows, ((commonLabels rows a).card - 1) :=
        sum_le_sum fun a on => by
          obtain ⟨i,j⟩ := a
          have bound := opposite_commonLabels_at_least_two (rows := rows) on
          omega
      _ ≤ _ := orderedOppositePairs_sum_common_sub_one_le_mass rows free (by decide)
  have sparse : (containedSets family occupied).card ≤ occupied.card :=
    (card_filter_le _ _).trans (card_image_le.trans pairBound)
  obtain ⟨cells,within,disjoint,mass⟩ := exists_large_subset_disjoint_contained_quadruples family occupied uniform sparse
  let kept := erasePieceIncidences rows (occupied \ cells)
  have sub := erasePieceIncidences_sublist rows (occupied \ cells)
  have exactCells : pieceIncidences kept univ = cells := by
    ext a
    simp only [mem_pieceIncidences,mem_univ,true_and]
    change a.2 ∈ erasePieceIncidences rows (occupied \ cells) a.1 ↔ a ∈ cells
    rw [mem_erasePieceIncidences,mem_sdiff]
    constructor
    · rintro ⟨on,no⟩
      exact by_contra fun off => no ⟨mem_pieceIncidences.mpr ⟨mem_univ _,on⟩,off⟩
    · intro on
      exact ⟨(mem_pieceIncidences.mp (within on)).2,fun no => no.2 on⟩
  refine ⟨kept,sub,?_,?_⟩
  · intro x i j k ij ik
    by_contra diff
    have jNe : j ≠ i := by
      intro eq
      subst j
      obtain ⟨_,⟨f,b⟩ | ⟨f,b⟩⟩ := ij <;> exact lt_asymm f.2.2 b.2.2
    obtain ⟨e,eOn,eFits,root,other,_⟩ := oppositePartner_quartet simple sub short ij
    obtain ⟨f,fOn,fFits,atRoot,_,fRows⟩ := oppositePartner_quartet simple sub short ik
    have apart : e ≠ f := by
      intro eq
      exact (fRows (j,x) (eq ▸ other)).elim jNe diff
    have separated := disjoint e eOn (exactCells ▸ eFits) f fOn (exactCells ▸ fFits) apart
    exact disjoint_left.mp separated root atRoot
  · rwa [← exactCells,pieceIncidences_card simple,pieceIncidences_card (fun i => (sub i).nodup (simple i))] at mass

/-- Original-average half-five regularization for short opposite row pairs. -/
theorem regularization_list_frozen_half_five_of_small_opposite_pairs {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (short : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_large_partner_sublists rows simple free
    (exists_partner_repair_of_small_opposite_pairs rows simple (fun _ h => free (h.trans (by decide))) short)
    hn hp dense long

/-- The same repair applies to literal distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_small_opposite_pairs {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (short : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_small_opposite_pairs
        rows (fun i => (valid i).2) free short hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OppositePairs

end OnlineReachabilityPreservers
