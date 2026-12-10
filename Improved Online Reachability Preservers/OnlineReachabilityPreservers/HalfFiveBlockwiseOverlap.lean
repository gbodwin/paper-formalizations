import OnlineReachabilityPreservers.HalfFiveCanonicalOppositeBlocks

/-! Add the protected mass and overlap excess over closed opposite blocks. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] {p : ℕ}

omit [Fintype V] [LinearOrder V] [Fintype C] in
private theorem mem_oppositeBlockRows (rows : Fin p → List V) (block : Fin p → V → C)
    {c : C} {i : Fin p} {x : V} :
    x ∈ oppositeBlockRows rows block c i ↔ x ∈ rows i ∧ block i x = c := by
  simp [oppositeBlockRows]

omit [Fintype V] [Fintype C] in
private theorem before_oppositeBlockRows (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (block : Fin p → V → C) {c : C} {i : Fin p} {x y : V} (step : Before rows i x y)
    (cx : block i x = c) (cy : block i y = c) : Before (oppositeBlockRows rows block c) i x y :=
  (listBefore_sublist_iff (simple i) List.filter_sublist
      ((mem_oppositeBlockRows rows block).mpr ⟨step.1,cx⟩)
      ((mem_oppositeBlockRows rows block).mpr ⟨step.2.1,cy⟩)).mpr step

omit [Fintype C] in
/-- Canonical marking of a cell is independent of the other blocks. -/
theorem maximalOppositeBlockMarks_none_iff (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) (i : Fin p) (x : V) :
    maximalCompatibleOppositeMarks (oppositeBlockRows rows block (block i x)) i x = none ↔
      maximalCompatibleOppositeMarks rows i x = none := by
  let piece := oppositeBlockRows rows block
  let localMarks : Fin p → V → Option (Fin p) := fun i x =>
    maximalCompatibleOppositeMarks (piece (block i x)) i x
  have restrict (c : C) : MarkedOppositeCohorts (piece c) (maximalCompatibleOppositeMarks rows) := by
    intro i j x y forward backward
    exact maximalCompatibleOppositeMarks_compatible rows
      (listBefore_of_sublist (simple i) List.filter_sublist forward)
      (listBefore_of_sublist (simple j) List.filter_sublist backward)
  have reassemble : MarkedOppositeCohorts rows localMarks := by
    intro i j x y forward backward
    obtain ⟨sameI,sameX,sameY⟩ := closed forward backward
    have a := before_oppositeBlockRows rows simple block forward rfl sameI.symm
    have b := before_oppositeBlockRows rows simple block backward sameY.symm sameX.symm
    simpa only [localMarks,← sameI,← sameX,← sameY] using
      (maximalCompatibleOppositeMarks_compatible (piece (block i x)) a b)
  constructor
  · intro none
    by_contra marked
    exact maximalCompatibleOppositeMarks_marks_of_compatible (restrict (block i x)) marked none
  · intro none
    by_contra marked
    exact maximalCompatibleOppositeMarks_marks_of_compatible reassemble marked none

omit [Fintype C] in
/-- Selecting unmarked incidences commutes with restricting to a closed block. -/
theorem unmarkedOppositeBlockRows_eq (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) (c : C) :
    unmarkedOppositeRows (oppositeBlockRows rows block c)
      (maximalCompatibleOppositeMarks (oppositeBlockRows rows block c)) =
    oppositeBlockRows (unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows)) block c := by
  funext i
  unfold unmarkedOppositeRows oppositeBlockRows
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hc : block i x = c
  · simp only [hc,decide_true,Bool.true_and,Bool.and_true,decide_eq_decide]
    exact hc ▸ (maximalOppositeBlockMarks_none_iff rows simple block closed i x)
  · simp [hc]

/-- The canonical protected mass is the sum of the protected block masses. -/
theorem sum_protectedOppositeBlockMass (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) :
    ∑ c, protectedIncidenceCount (oppositeBlockRows rows block c)
      (maximalCompatibleOppositeMarks (oppositeBlockRows rows block c)) =
    protectedIncidenceCount rows (maximalCompatibleOppositeMarks rows) := by
  unfold protectedIncidenceCount
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [card_eq_sum_card_fiberwise (f := block i) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro c _
  congr 1
  ext x
  simp only [mem_filter,List.mem_toFinset,mem_oppositeBlockRows]
  constructor
  · rintro ⟨⟨on,hc⟩,protectedCell⟩
    have same := maximalOppositeBlockMarks_none_iff rows simple block closed i x
    exact ⟨⟨on,fun absent => protectedCell (hc ▸ same.mpr absent)⟩,hc⟩
  · rintro ⟨⟨on,protectedCell⟩,hc⟩
    have same := maximalOppositeBlockMarks_none_iff rows simple block closed i x
    exact ⟨⟨on,hc⟩,fun absent => protectedCell (same.mp (hc.symm ▸ absent))⟩

private def commonLabels (rows : Fin p → List V) (a : Fin p × Fin p) : Finset V :=
  (rows a.1).toFinset ∩ (rows a.2).toFinset

omit [Fintype V] in
private theorem mem_commonLabels (rows : Fin p → List V) (a : Fin p × Fin p) (x : V) :
    x ∈ commonLabels rows a ↔ x ∈ rows a.1 ∧ x ∈ rows a.2 := by
  simp [commonLabels]

omit [Fintype V] [Fintype C] in
/-- Each opposite row pair is assigned to a unique block, where it
retains exactly its original set of common labels. -/
theorem opposite_pair_unique_block (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (block : Fin p → V → C)
    (closed : OppositeComparisonsStayInBlocks rows block) {a : Fin p × Fin p}
    (on : a ∈ orderedOppositePairs rows) :
    ∃ c, (∀ d, a ∈ orderedOppositePairs (oppositeBlockRows rows block d) ↔ d = c) ∧
      ((oppositeBlockRows rows block c a.1).toFinset ∩ (oppositeBlockRows rows block c a.2).toFinset) =
        ((rows a.1).toFinset ∩ (rows a.2).toFinset) := by
  obtain ⟨x,early,y,forward⟩ := mem_orderedOppositePairs.mp on
  have ends : x ∈ rows a.1 ∧ x ∈ rows a.2 ∧ y ∈ rows a.1 ∧ y ∈ rows a.2 ∧ x ≠ y := by
    rcases forward with ⟨f,b⟩ | ⟨f,b⟩
    · exact ⟨f.1,b.2.1,f.2.1,b.1,listBefore_ne f⟩
    · exact ⟨b.2.1,f.1,b.1,f.2.1,listBefore_ne f⟩
  let c := block a.1 x
  have localize {z : V} (h1 : z ∈ rows a.1) (h2 : z ∈ rows a.2) (apart : x ≠ z) :
      block a.2 x = c ∧ block a.1 z = c ∧ block a.2 z = c := by
    rcases listBefore_total ends.1 h1 apart with f | f <;>
      rcases listBefore_total ends.2.1 h2 apart with b | b
    · exact (no_parallel_list_steps free le_rfl early.ne f b).elim
    · obtain ⟨a,b,d⟩ := closed f b
      exact ⟨b.symm,a.symm,d.symm⟩
    · obtain ⟨a,b,d⟩ := closed b f
      exact ⟨b,d.symm.trans b,a.symm.trans b⟩
    · exact (no_parallel_list_steps free le_rfl early.ne f b).elim
  have allCommon {z : V} (h1 : z ∈ rows a.1) (h2 : z ∈ rows a.2) :
      block a.1 z = c ∧ block a.2 z = c := by
    by_cases eq : z = x
    · subst z
      exact ⟨rfl,(localize ends.2.2.1 ends.2.2.2.1 ends.2.2.2.2).1⟩
    · exact (localize h1 h2 (Ne.symm eq)).2
  have both : commonLabels (oppositeBlockRows rows block c) a = commonLabels rows a := by
    ext z
    simp only [mem_commonLabels,mem_oppositeBlockRows]
    exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h =>
      ⟨⟨h.1,(allCommon h.1 h.2).1⟩,⟨h.2,(allCommon h.1 h.2).2⟩⟩⟩
  refine ⟨c,?_,both⟩
  intro d
  constructor
  · intro onD
    obtain ⟨z,_,w,dir | dir⟩ := mem_orderedOppositePairs.mp onD
    · obtain ⟨z1,whereZ⟩ := (mem_oppositeBlockRows rows block).mp dir.1.1
      have z2 := (mem_oppositeBlockRows rows block).mp dir.2.2.1
      exact whereZ.symm.trans (allCommon z1 z2.1).1
    · obtain ⟨z1,whereZ⟩ := (mem_oppositeBlockRows rows block).mp dir.2.2.1
      have z2 := (mem_oppositeBlockRows rows block).mp dir.1.1
      exact whereZ.symm.trans (allCommon z1 z2.1).1
  · rintro rfl
    have lift {i u v} (step : Before rows i u v) (onU : block i u = c) (onV : block i v = c) :
        Before (oppositeBlockRows rows block c) i u v :=
      before_oppositeBlockRows rows simple block step onU onV
    have hx := allCommon ends.1 ends.2.1
    have hy := allCommon ends.2.2.1 ends.2.2.2.1
    apply mem_orderedOppositePairs.mpr
    refine ⟨x,early,y,?_⟩
    exact forward.imp (fun ⟨f,b⟩ => ⟨lift f hx.1 hy.1,lift b hy.2 hx.2⟩)
      (fun ⟨f,b⟩ => ⟨lift f hx.2 hy.2,lift b hy.1 hx.1⟩)

omit [Fintype V] [Fintype C] in
private theorem orderedOppositePairs_oppositeBlockRows_subset (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (block : Fin p → V → C) (c : C) :
    orderedOppositePairs (oppositeBlockRows rows block c) ⊆ orderedOppositePairs rows := by
  intro a on
  obtain ⟨x,early,y,dir⟩ := mem_orderedOppositePairs.mp on
  have lift {i u v} : Before (oppositeBlockRows rows block c) i u v → Before rows i u v :=
    listBefore_of_sublist (simple i) List.filter_sublist
  exact mem_orderedOppositePairs.mpr ⟨x,early,y,
    dir.imp (fun h => ⟨lift h.1,lift h.2⟩) (fun h => ⟨lift h.1,lift h.2⟩)⟩

omit [Fintype V] in
/-- Any weight depending on the number of shared labels on an opposite
pair can be counted separately in the blocks. -/
theorem sum_oppositeBlockRows_overlapWeights (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (block : Fin p → V → C)
    (closed : OppositeComparisonsStayInBlocks rows block) (weight : ℕ → ℕ) :
    (∑ c, ∑ a ∈ orderedOppositePairs (oppositeBlockRows rows block c),
      weight (((oppositeBlockRows rows block c a.1).toFinset ∩
        (oppositeBlockRows rows block c a.2).toFinset).card)) =
      ∑ a ∈ orderedOppositePairs rows, weight (((rows a.1).toFinset ∩ (rows a.2).toFinset).card) := by
  let pairs := orderedOppositePairs rows
  let localPairs (c : C) := orderedOppositePairs (oppositeBlockRows rows block c)
  change (∑ c, ∑ a ∈ localPairs c, weight (commonLabels (oppositeBlockRows rows block c) a).card) =
    ∑ a ∈ pairs, weight (commonLabels rows a).card
  calc
    _ = ∑ c, ∑ a ∈ pairs, if a ∈ localPairs c then
        weight (commonLabels (oppositeBlockRows rows block c) a).card else 0 := by
      apply sum_congr rfl
      intro c _
      rw [← sum_filter]
      congr 1
      ext a
      exact ⟨fun on => mem_filter.mpr
        ⟨orderedOppositePairs_oppositeBlockRows_subset rows simple block c on,on⟩,
        fun on => (mem_filter.mp on).2⟩
    _ = ∑ a ∈ pairs, ∑ c, if a ∈ localPairs c then
        weight (commonLabels (oppositeBlockRows rows block c) a).card else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a on
      obtain ⟨c,unique,shared⟩ := opposite_pair_unique_block rows simple free block closed on
      simp_rw [show ∀ d, a ∈ localPairs d ↔ d = c from unique]
      simp [shared,commonLabels]

/-- Blockwise canonical marking makes the unmarked overlap excess additive. -/
theorem sum_unmarkedOppositeBlockRows_overlapExcess (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 2)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) :
    (∑ c, oppositePairOverlapExcess
      (unmarkedOppositeRows (oppositeBlockRows rows block c)
        (maximalCompatibleOppositeMarks (oppositeBlockRows rows block c)))) =
    oppositePairOverlapExcess (unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows)) := by
  let residual := unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows)
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have stay : OppositeComparisonsStayInBlocks residual block := by
    intro i j x y forward backward
    exact closed (listBefore_of_sublist (simple i) (sub i) forward)
      (listBefore_of_sublist (simple j) (sub j) backward)
  simp_rw [unmarkedOppositeBlockRows_eq rows simple block closed]
  exact sum_oppositeBlockRows_overlapWeights residual (fun i => (sub i).nodup (simple i))
    (localOrderAdmissible_of_sublist (half := true) simple sub free) block stay (· - 2)

omit [Fintype V] [Fintype C] in
/-- Restricting to a block does not increase the largest opposite overlap excess. -/
theorem largestOppositeOverlapExcess_oppositeBlockRows_le (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (block : Fin p → V → C) (c : C) :
    largestOppositeOverlapExcess (oppositeBlockRows rows block c) ≤ largestOppositeOverlapExcess rows := by
  unfold largestOppositeOverlapExcess
  apply Finset.sup_le
  intro a on
  have global := orderedOppositePairs_oppositeBlockRows_subset rows simple block c on
  apply le_trans _ (Finset.le_sup (f := fun a : Fin p × Fin p => (commonLabels rows a).card - 2) global)
  apply Nat.sub_le_sub_right
  apply card_le_card
  intro x onX
  obtain ⟨h1,h2⟩ := (mem_commonLabels _ _ _).mp onX
  exact (mem_commonLabels _ _ _).mpr
    ⟨((mem_oppositeBlockRows rows block).mp h1).1,((mem_oppositeBlockRows rows block).mp h2).1⟩


omit [Fintype V] in
private theorem protectedIncidenceCount_le_mass (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (marks : Fin p → V → Option (Fin p)) :
    protectedIncidenceCount rows marks ≤ ∑ i, (rows i).length := by
  apply sum_le_sum
  intro i _
  rw [← List.toFinset_card_of_nodup (simple i)]
  exact card_filter_le _ _

private theorem widen_overlap_charge {q Q M P K : ℕ}
    (overlap : q ≤ Q) (protectedFit : P ≤ M)
    (paid : (q+3)*M+(q+2)*P ≤ (2*q+5)*K) :
    (Q+3)*M+(Q+2)*P ≤ (2*Q+5)*K := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le overlap
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le protectedFit
  have cross :
      (2*q+5)*(((q+d)+3)*(P+a)+((q+d)+2)*P) + d*a =
        (2*(q+d)+5)*((q+3)*(P+a)+(q+2)*P) := by ring
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*q+5)
  calc
    _ ≤ _ + d*a := Nat.le_add_right _ _
    _ = _ := cross
    _ ≤ (2*(q+d)+5)*((2*q+5)*K) := Nat.mul_le_mul_left _ paid
    _ = _ := by ring

/-- The separately rounded block estimates dominate the whole-family
estimate, including its maximum-overlap branch. -/
theorem oppositePartnerRepairBound_le_sum_blocks (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 2)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) :
    oppositePartnerRepairBound rows ≤ ∑ c, oppositePartnerRepairBound (oppositeBlockRows rows block c) := by
  let pieces := oppositeBlockRows rows block
  let mass (rs : Fin p → List V) := ∑ i, (rs i).length
  let protectedMass (rs : Fin p → List V) := protectedIncidenceCount rs (maximalCompatibleOppositeMarks rs)
  let residual (rs : Fin p → List V) := unmarkedOppositeRows rs (maximalCompatibleOppositeMarks rs)
  let excess (rs : Fin p → List V) := oppositePairOverlapExcess (residual rs)
  let width (rs : Fin p → List V) := largestOppositeOverlapExcess (residual rs)
  let B (rs : Fin p → List V) := oppositePartnerRepairBound rs
  let K := ∑ c, B (pieces c)
  have massEq : ∑ c, mass (pieces c) = mass rows := sum_oppositeBlockRows_mass rows simple block
  have protectedEq : ∑ c, protectedMass (pieces c) = protectedMass rows :=
    sum_protectedOppositeBlockMass rows simple block closed
  have excessEq : ∑ c, excess (pieces c) = excess rows :=
    sum_unmarkedOppositeBlockRows_overlapExcess rows simple free block closed
  have widthLe (c : C) : width (pieces c) ≤ width rows := by
    change largestOppositeOverlapExcess (residual (pieces c)) ≤ largestOppositeOverlapExcess (residual rows)
    rw [show residual (pieces c) = oppositeBlockRows (residual rows) block c from
      unmarkedOppositeBlockRows_eq rows simple block closed c]
    exact largestOppositeOverlapExcess_oppositeBlockRows_le _ (fun i => List.filter_sublist.nodup (simple i)) block c
  have localCharges (rs : Fin p → List V) :
      mass rs + protectedMass rs ≤ 2*B rs ∧
      6*mass rs+4*protectedMass rs ≤ 10*B rs+excess rs ∧
      (width rs+3)*mass rs+(width rs+2)*protectedMass rs ≤ (2*width rs+5)*B rs := by
    let m := mass rs
    let h := protectedMass rs
    let e := excess rs
    let q := width rs
    change m+h ≤ 2*B rs ∧ 6*m+4*h ≤ 10*B rs+e ∧ (q+3)*m+(q+2)*h ≤ (2*q+5)*B rs
    have first : (m+h+1)/2 ≤ B rs := le_max_left _ _
    have second : (6*m+4*h-e+9)/10 ≤ B rs :=
      (le_max_left _ _).trans (le_max_right _ _)
    have final : (((q+3)*m+(q+2)*h+(2*q+4))/(2*q+5)) ≤ B rs :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)] at final
    exact ⟨by omega,by omega,by omega⟩
  have halfCharge : mass rows + protectedMass rows ≤ 2*K := by
    rw [← massEq,← protectedEq,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun c _ => (localCharges (pieces c)).1
  have excessCharge : 6*mass rows+4*protectedMass rows ≤ 10*K+excess rows := by
    rw [← massEq,← protectedEq,← excessEq,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun c _ => (localCharges (pieces c)).2.1
  have widthCharge : (width rows+3)*mass rows+(width rows+2)*protectedMass rows ≤ (2*width rows+5)*K := by
    rw [← massEq,← protectedEq,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun c _ => widen_overlap_charge (widthLe c)
      (protectedIncidenceCount_le_mass (pieces c) (fun i => List.filter_sublist.nodup (simple i)) _)
      (localCharges (pieces c)).2.2
  change max ((mass rows+protectedMass rows+1)/2)
    (max ((6*mass rows+4*protectedMass rows-excess rows+9)/10)
      (((width rows+3)*mass rows+(width rows+2)*protectedMass rows+(2*width rows+4))/(2*width rows+5))) ≤ K
  apply max_le (by omega)
  apply max_le (by omega)
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

/-- Blockwise canonical marking makes the initial unmarked overlap charge additive. -/
theorem sum_unmarkedOppositeBlockRows_overlapPotential (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 2)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) :
    (∑ c, oppositePairOverlapPotential
      (unmarkedOppositeRows (oppositeBlockRows rows block c)
        (maximalCompatibleOppositeMarks (oppositeBlockRows rows block c)))) =
    oppositePairOverlapPotential (unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows)) := by
  let residual := unmarkedOppositeRows rows (maximalCompatibleOppositeMarks rows)
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have stay : OppositeComparisonsStayInBlocks residual block := by
    intro i j x y forward backward
    exact closed (listBefore_of_sublist (simple i) (sub i) forward)
      (listBefore_of_sublist (simple j) (sub j) backward)
  simp_rw [unmarkedOppositeBlockRows_eq rows simple block closed]
  exact sum_oppositeBlockRows_overlapWeights residual (fun i => (sub i).nodup (simple i))
    (localOrderAdmissible_of_sublist (half := true) simple sub free) block stay (· - 1)

end OnlineReachabilityPreservers
