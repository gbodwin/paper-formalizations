import OnlineReachabilityPreservers.HalfFiveLocalPartnerCleaning
import OnlineReachabilityPreservers.HalfFiveMatchedPartnerCleaning
import OnlineReachabilityPreservers.HalfFivePartnerForestGroups
import OnlineReachabilityPreservers.FullSevenMirrorMiddle

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- At marked rows, any opposite comparison goes to the prescribed
partner, which must also be marked. Unmarked rows may have many partners. -/
def MarkedOppositePartners {I V : Type*} [DecidableEq V]
    (rows : I → List V) (marked : Finset I) (mate : I → I) : Prop :=
  ∀ ⦃i j x y⦄, i ∈ marked → Before rows i x y → Before rows j y x →
    mate i = j ∧ j ∈ marked

/-- An exact reverse supplies the opposite of every original comparison. -/
private theorem before_reverse_row {I V : Type*} [DecidableEq V]
    {rows : I → List V} {i j : I} {x y : V}
    (simple : (rows i).Nodup) (rev : rows j = (rows i).reverse)
    (step : Before rows i x y) : Before rows j y x := by
  obtain ⟨left,right,order⟩ := step
  unfold SourceAudit.BeforeIn
  rw [rev]
  refine ⟨List.mem_reverse.mpr right,List.mem_reverse.mpr left,?_⟩
  rw [list_idxOf_reverse_of_nodup simple right,list_idxOf_reverse_of_nodup simple left]
  have xCap := List.idxOf_lt_length_of_mem left
  have yCap := List.idxOf_lt_length_of_mem right
  omega

/-- A half-two-free family cannot have another opposite partner for a
marked row with a prescribed exact reverse. -/
theorem markedOppositePartners_of_exact_reversals {I V : Type*} [LinearOrder I] [DecidableEq V]
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup) (marked : Finset I) (mate : I → I)
    (free : HalfBridgeFree (Before rows) 2)
    (paired : ∀ i ∈ marked, mate i ∈ marked ∧ rows (mate i) = (rows i).reverse) :
    MarkedOppositePartners rows marked mate := by
  intro i j x y chosen forward backward
  have partnerStep := before_reverse_row (simple i) (paired i chosen).2 forward
  have eq : mate i = j := by
    by_contra apart
    exact no_parallel_list_steps free (by decide) apart partnerStep backward
  exact ⟨eq,eq ▸ (paired i chosen).1⟩

/-- A marked row's opposite-partner restriction survives comparisons
being dropped and labels being copied within rows. -/
theorem MarkedOppositePartners.of_project {I V W : Type*} [DecidableEq V] [DecidableEq W]
    {rows : I → List V} {copies : I → List W} {marked : Finset I} {mate : I → I}
    (matched : MarkedOppositePartners rows marked mate) (project : W → V)
    (step : ∀ ⦃i x y⦄, Before copies i x y → Before rows i (project x) (project y)) :
    MarkedOppositePartners copies marked mate :=
  fun {_ _ _ _} on forward backward => matched on (step forward) (step backward)

private theorem full_local_block_card {V : Type*} [LinearOrder V] (row : List V)
    (simple : row.Nodup) {w b : ℕ} (positive : 0 < w) (full : b < row.length/w) :
    (localPathBlock row w b).toFinset.card = w := by
  refine le_antisymm ((List.toFinset_card_le _).trans (localPathBlock_length row simple positive b)) ?_
  have within (t : Fin w) : b*w+t.val < row.length := by
    have bound := (Nat.le_div_iff_mul_le positive).mp (show b+1 ≤ row.length/w from full)
    rw [Nat.add_mul,Nat.one_mul] at bound
    exact (Nat.add_lt_add_left t.isLt _).trans_le bound
  let item (t : Fin w) := row[b*w+t.val]'(within t)
  have rank (t : Fin w) : row.idxOf (item t) = b*w+t.val := simple.idxOf_getElem _ _
  calc
    w = (univ : Finset (Fin w)).card := by simp
    _ ≤ (localPathBlock row w b).toFinset.card := by
      apply card_le_card_of_injOn item
      · intro t _
        apply List.mem_toFinset.mpr
        apply mem_localPathBlock.mpr
        refine ⟨List.getElem_mem _,?_⟩
        rw [rank,Nat.add_comm,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt t.isLt,Nat.zero_add]
      · intro x _ y _ eq
        have sameRank := congrArg (List.idxOf · row) eq
        rw [rank,rank] at sameRank
        exact Fin.ext (Nat.add_left_cancel sameRank)

private theorem opposite_reaches_backward {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {rows : I → List V} {i : I} {x y : V} (reverse : Before rows i y x) :
    y ∈ reachIn (listPiecePrecedenceGraph rows) x 1 :=
  reachIn_succ.mpr (Or.inr ⟨x,listPiecePrecedenceGraph_edge.mpr ⟨i,reverse⟩,target_mem_reachIn _ _ _⟩)

/-- An opposite comparison is either unmarked at all four incidences or
it links two prescribed partner cohorts. -/
def MarkedOppositeCohorts {I V : Type*} [DecidableEq V] (rows : I → List V)
    (mate : I → V → Option I) : Prop :=
  ∀ ⦃i j x y⦄, Before rows i x y → Before rows j y x →
    (mate i x = none ∧ mate i y = none ∧ mate j x = none ∧ mate j y = none) ∨
    (mate i x = some j ∧ mate i y = some j ∧ mate j x = some i ∧ mate j y = some i)

/-- Ordered projection transfers the quartet condition even if one
cohort loses more of its labels than the other. -/
theorem MarkedOppositeCohorts.of_project {I V W : Type*} [DecidableEq V] [DecidableEq W]
    {rows : I → List V} {copies : I → List W} {mate : I → V → Option I}
    (matched : MarkedOppositeCohorts rows mate) (project : W → V)
    (step : ∀ ⦃i x y⦄, Before copies i x y → Before rows i (project x) (project y)) :
    MarkedOppositeCohorts copies (fun i x => mate i (project x)) :=
  fun {_ _ _ _} forward backward => matched (step forward) (step backward)

/-- Synchronize each marked partner cohort independently. Only components
containing an unmarked occurrence need to fit without a synchronized cut. -/
theorem split_half_five_of_marked_opposite_cohorts {V : Type*} [LinearOrder V] [Fintype V]
    {p w : ℕ} {rows : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5) (positive : 0 < w)
    (mate : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (room : ∀ i, ∀ x ∈ rows i, mate i x = none → (shortReturnRowComponent rows 4 i x).card ≤ w) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List V),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      (∀ i, (pieces i).length ≤ w) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ x, (occurrences (fun i => (pieces i).toFinset) x).card =
        (occurrences (fun i => (rows i).toFinset) x).card) ∧
      ({i ∈ univ | (pieces i).length ≤ w/2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  classical
  let cohort (i j : Fin p) := (rows i).filter fun x => decide (mate i x = some j)
  let order (i j : Fin p) := pairedWidthRow (cohort i j) (cohort j i)
  let block (i j : Fin p) (x : V) := (order i j).idxOf x/w
  let graph (i : Fin p) := shortReturnRowGraph rows 4 i
  let key (i : Fin p) (x : V) : (Fin p × ℕ) ⊕ V :=
    match mate i x with
    | some j => Sum.inl (j,block i j x)
    | none => Sum.inr (componentLabel (graph i) x)
  let linked (i : Fin p) (x y : V) := x ∈ rows i ∧ y ∈ rows i ∧ key i x = key i y
  have onOrder {i j : Fin p} {x : V} :
      x ∈ order i j ↔ x ∈ rows i ∧ mate i x = some j := by
    simp [order,cohort]
  have fixed (i j : Fin p) (k : ℕ) :
      ((rows i).toFinset.filter (fun x => key i x = Sum.inl (j,k))) =
        (localPathBlock (order i j) w k).toFinset := by
    ext x
    simp only [mem_filter,List.mem_toFinset,mem_localPathBlock,onOrder]
    cases h : mate i x <;> simp (config := {contextual := true}) [key,h,block,and_assoc]
  have boundedGroups (i : Fin p) :
      ∃ groups, CappedPathPartition (rows i).toFinset (linked i) w groups := by
    apply CappedPathPartition.of_labels _ _ (key i) _
    · intro a
      rcases a with ⟨j,k⟩ | label
      · rw [fixed]
        exact (List.toFinset_card_le _).trans
          (localPathBlock_length _ (pairedWidthRow_simple _ _) positive k)
      · let fiber := (rows i).toFinset.filter (fun x => key i x = Sum.inr label)
        change fiber.card ≤ w
        by_cases empty : fiber = ∅
        · simp [empty]
        · have info {x : V} (on : x ∈ fiber) :
              x ∈ rows i ∧ mate i x = none ∧ componentLabel (graph i) x = label := by
            obtain ⟨listed,labeled⟩ := mem_filter.mp on
            refine ⟨List.mem_toFinset.mp listed, ?_⟩
            cases h : mate i x with
            | none => exact ⟨rfl, by simpa [key,h] using labeled⟩
            | some j => simp [key,h] at labeled
          obtain ⟨x,on⟩ := nonempty_iff_ne_empty.mpr empty
          have xInfo := info on
          have incl : fiber ⊆ shortReturnRowComponent rows 4 i x := by
            intro y there
            have yInfo := info there
            exact mem_filter.mpr ⟨List.mem_toFinset.mpr yInfo.1, yInfo.2.2.trans xInfo.2.2.symm⟩
          exact (card_le_card incl).trans (room i x xInfo.1 xInfo.2.1)
    · rintro x y ⟨left,right,same⟩
      exact ⟨List.mem_toFinset.mpr left,List.mem_toFinset.mpr right,same⟩
  refine split_of_capped_path_partitions_preserving_with_width simple linked boundedGroups
    (fun _ pieces => HalfBridgeFree (Before pieces) 5) ?_
  intro sizes pieces pieceSimple pieceWidth members covers steps apart together
  let J := Σₗ i : Fin p, Fin (sizes i)
  have mono : Monotone (fun i : J => i.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  have rigid {i : J} {j : Fin p} {x y : V}
      (markedX : mate i.fst x = some j) (markedY : mate i.fst y = some j)
      (left : x ∈ pieces i) (right : y ∈ pieces i) : block i.fst j x = block i.fst j y := by
    have earlier {u v : V} (onU : u ∈ pieces i) (onV : v ∈ pieces i)
        (markU : mate i.fst u = some j) (markV : mate i.fst v = some j)
        (lt : block i.fst j u < block i.fst j v) : False := by
      have oldV : v ∈ order i.fst j := onOrder.mpr ⟨members onV,markV⟩
      have lengthV := List.idxOf_lt_length_of_mem oldV
      have blockCap : block i.fst j v ≤ (order i.fst j).length/w :=
        Nat.div_le_div_right lengthV.le
      let chunk := (localPathBlock (order i.fst j) w (block i.fst j u)).toFinset
      have full : chunk.card = w :=
        full_local_block_card _ (pairedWidthRow_simple _ _) positive (lt.trans_le blockCap)
      have info {z : V} (on : z ∈ chunk) : z ∈ rows i.fst ∧
          mate i.fst z = some j ∧ block i.fst j z = block i.fst j u := by
        have ob := mem_localPathBlock.mp (List.mem_toFinset.mp on)
        exact ⟨(onOrder.mp ob.1).1,(onOrder.mp ob.1).2,ob.2⟩
      have eq : (pieces i).toFinset = chunk :=
        packed_piece_eq_of_full_protected_subset linked
          (fun {_ _} h => covers h) (fun {_ _ _ _} eq a b c => together eq a b c)
          (pieceWidth i) full
          (fun _ on => List.mem_toFinset.mpr (info on).1) (fun z on => by
            obtain ⟨row,markedZ,rank⟩ := info on
            exact ⟨members onU,row,by simp [key,markU,markedZ,rank]⟩) onU
      exact lt.ne (info (eq ▸ List.mem_toFinset.mpr onV)).2.2.symm
    rcases lt_trichotomy (block i.fst j x) (block i.fst j y) with less | eq | greater
    · exact (earlier left right markedX markedY less).elim
    · exact eq
    · exact (earlier right left markedY markedX greater).elim
  have align {i j : Fin p} {x y : V}
      (forward : Before rows i x y) (backward : Before rows j y x)
      (on : ∃ a : J, a.fst = i ∧ x ∈ pieces a ∧ y ∈ pieces a) :
      ∃ b : J, b.fst = j ∧ y ∈ pieces b ∧ x ∈ pieces b := by
    obtain ⟨a,atA,onX,onY⟩ := on
    obtain ⟨b,atB,thereY⟩ := covers backward.1
    obtain ⟨c,atC,thereX⟩ := covers backward.2.1
    have labelEq : key j y = key j x := by
      rcases matched forward backward with ⟨_,_,jX,jY⟩ | ⟨iX,iY,jX,jY⟩
      · have contact : Before rows j y x ∧ x ∈ reachIn (listPiecePrecedenceGraph rows) y 1 :=
          ⟨backward,opposite_reaches_backward forward⟩
        have edge : Edge (graph j) y x := shortReturnRowGraph_edge.mpr (Or.inl contact)
        have rev : Edge (graph j) x y := shortReturnRowGraph_edge.mpr (Or.inr contact)
        have same : componentLabel (graph j) y = componentLabel (graph j) x :=
          componentLabel_eq.mpr ⟨.tail .refl edge,.tail .refl rev⟩
        simp [key,jX,jY,same]
      · have sameX : block i j x = block j i x := by
          apply congrArg (· / w)
          exact pairedWidthRow_idxOf_eq (by simp [cohort,forward.1,iX])
            (by simp [cohort,backward.2.1,jX])
        have sameY : block i j y = block j i y := by
          apply congrArg (· / w)
          exact pairedWidthRow_idxOf_eq (by simp [cohort,forward.2.1,iY])
            (by simp [cohort,backward.1,jY])
        have eq : block i j x = block i j y :=
          atA ▸ rigid (atA ▸ iX) (atA ▸ iY) onX onY
        have equal : block j i y = block j i x := sameY.symm.trans (eq.symm.trans sameX)
        simp [key,jX,jY,equal]
    have contact : linked j y x := ⟨backward.1,backward.2.1,labelEq⟩
    have same := together (atB.trans atC.symm) thereY thereX (atB.symm ▸ contact)
    exact ⟨b,atB,thereY,same.symm ▸ thereX⟩
  apply halfFive_of_alignedOppositePieces free pieceSimple mono (fun {_ _ _} h => steps h)
    (fun {_ _ _} different eq left right => apart different eq left right)
  intro i j x y forward backward
  constructor
  · intro inI
    obtain ⟨b,atB,left,right⟩ := align forward backward inI
    exact ⟨b,atB,right,left⟩
  · rintro ⟨b,atB,left,right⟩
    exact align backward forward ⟨b,atB,right,left⟩

private def rowPartnerMark {I V : Type*} [DecidableEq I] (marked : Finset I) (mate : I → I)
    (i : I) (_ : V) : Option I :=
  if i ∈ marked then some (mate i) else none

private theorem MarkedOppositePartners.to_cohorts {I V : Type*} [DecidableEq I] [DecidableEq V]
    {rows : I → List V} {marked : Finset I} {mate : I → I}
    (matched : MarkedOppositePartners rows marked mate) :
    MarkedOppositeCohorts rows (rowPartnerMark marked mate) := by
  intro i j x y forward backward
  by_cases onI : i ∈ marked
  · obtain ⟨iMate,onJ⟩ := matched onI forward backward
    have jMate := (matched onJ backward forward).1
    exact Or.inr (by simp [rowPartnerMark,onI,onJ,iMate,jMate])
  · have onJ : j ∉ marked := fun h => onI (matched h backward forward).2
    exact Or.inl (by simp [rowPartnerMark,onI,onJ])

/-- Pack the marked partners using aligned common-label ranks. Only the
unmarked rows require the direct-opposite component bound. -/
theorem split_half_five_of_marked_opposite_partners {V : Type*} [LinearOrder V] [Fintype V]
    {p w : ℕ} {rows : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5) (positive : 0 < w)
    (marked : Finset (Fin p)) (mate : Fin p → Fin p)
    (matched : MarkedOppositePartners rows marked mate)
    (room : ∀ i ∉ marked, ∀ x ∈ rows i, (shortReturnRowComponent rows 4 i x).card ≤ w) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List V),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      (∀ i, (pieces i).length ≤ w) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ x, (occurrences (fun i => (pieces i).toFinset) x).card =
        (occurrences (fun i => (rows i).toFinset) x).card) ∧
      ({i ∈ univ | (pieces i).length ≤ w/2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  apply split_half_five_of_marked_opposite_cohorts simple free positive
    (rowPartnerMark marked mate) matched.to_cohorts
  intro i x on unmarked
  exact room i (by simpa [rowPartnerMark] using unmarked) x on

/-- The high-degree branching score can use a packing that aligns
marked cohorts and bounds the components of unmarked incidences. -/
theorem regularization_list_frozen_half_five_of_marked_opposite_cohorts_and_high_degree_branching
    {n p M : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (componentCap : ∀ i, ∀ x ∈ rows i, mate i x = none →
      (shortReturnRowComponent rows 4 i x).card ≤ 4*M/p)
    (room : 3*M+4*highDegreeBranchingCount rows (4*M/n) ≤ 4*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_high_degree_branching_using rows simple free
    hn hp dense long upper room
  intro sizes copies copySimple copyFree projectSub
  let W := Σₗ v : Fin n, Fin (sizes v)
  let project (v : W) := v.fst
  have lifts {i : Fin p} {x y : W} (step : Before copies i x y) : Before rows i (project x) (project y) :=
    listBefore_of_sublist (simple i) (projectSub i)
      (listBefore_map project ((projectSub i).nodup (simple i)) step)
  have copyMatched := matched.of_project project (fun {_ _ _} step => lifts step)
  refine split_half_five_of_marked_opposite_cohorts copySimple copyFree
    (four_average_width hp long).1 (fun i x => mate i (project x)) copyMatched ?_
  intro i x on unmarked
  have original := (projectSub i).subset (List.mem_map_of_mem (f := project) on)
  exact (shortReturnRowComponent_card_le_project_sublist project simple projectSub 4 i x).trans
    (componentCap i (project x) original unmarked)

/-- The high-degree branching score can use a packing that aligns the
marked rows and reserves the opposite-component bound for the rest. -/
theorem regularization_list_frozen_half_five_of_marked_opposite_partners_and_high_degree_branching
    {n p M : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M)
    (marked : Finset (Fin p)) (mate : Fin p → Fin p)
    (matched : MarkedOppositePartners rows marked mate)
    (componentCap : ∀ i ∉ marked, ∀ x ∈ rows i, (shortReturnRowComponent rows 4 i x).card ≤ 4*M/p)
    (room : 3*M+4*highDegreeBranchingCount rows (4*M/n) ≤ 4*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_marked_opposite_cohorts_and_high_degree_branching
    rows simple free hn hp dense long upper (rowPartnerMark marked mate) matched.to_cohorts _ room
  intro i x on unmarked
  exact componentCap i (by simpa [rowPartnerMark] using unmarked) x on

private theorem opposite_of_reaches_backward {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {rows : I → List V} {i : I} {x y : V} (forward : Before rows i x y)
    (backward : y ∈ reachIn (listPiecePrecedenceGraph rows) x 1) :
    ∃ j, Before rows j y x := by
  rcases reachIn_succ.mp backward with stays | ⟨z,edge,stays⟩
  · have eq : y = x := by simpa [reachIn] using stays
    exact (forward.2.2.ne (congrArg (fun v => (rows i).idxOf v) eq.symm)).elim
  · have eq : z = x := by simpa [reachIn] using stays
    exact listPiecePrecedenceGraph_edge.mp (eq ▸ edge)

private theorem oppositeRowGraph_symm {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
    {rows : Fin p → List V} {i : Fin p} {x y : V}
    (edge : Edge (shortReturnRowGraph rows 4 i) x y) :
    Edge (shortReturnRowGraph rows 4 i) y x :=
  shortReturnRowGraph_edge.mpr (shortReturnRowGraph_edge.mp edge).symm

private theorem oppositeRowReach_symm {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
    {rows : Fin p → List V} {i : Fin p} {x y : V}
    (path : Reach (shortReturnRowGraph rows 4 i) x y) :
    Reach (shortReturnRowGraph rows 4 i) y x := by
  induction path with
  | refl => exact .refl
  | tail _ edge prev => exact (Relation.ReflTransGen.single (oppositeRowGraph_symm edge)).trans prev

private theorem oppositeRowLabel_eq_of_reach {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
    {rows : Fin p → List V} {i : Fin p} {x y : V}
    (path : Reach (shortReturnRowGraph rows 4 i) x y) :
    componentLabel (shortReturnRowGraph rows 4 i) x = componentLabel (shortReturnRowGraph rows 4 i) y :=
  componentLabel_eq.mpr ⟨path,oppositeRowReach_symm path⟩

/-- On one overlong component, all edges must use its prescribed opposite
row. This condition only constrains the connected group, so the same input
row can have several protected groups and also have unprotected branching. -/
def SinglePartnerLargeOppositeComponents {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
    (rows : Fin p → List V) (width : ℕ) (partner : Fin p → V → Fin p) : Prop :=
  ∀ ⦃i j x y⦄, Before rows i x y → Before rows j y x →
    width < (shortReturnRowComponent rows 4 i x).card →
    partner i (componentLabel (shortReturnRowGraph rows 4 i) x) = j

/-- Protect a component exactly when its size exceeds the width, using
the prescribed partner of that component's label. -/
noncomputable def markLargeOppositeComponents {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
    (rows : Fin p → List V) (width : ℕ) (partner : Fin p → V → Fin p)
    (i : Fin p) (x : V) : Option (Fin p) :=
  if width < (shortReturnRowComponent rows 4 i x).card then
    some (partner i (componentLabel (shortReturnRowGraph rows 4 i) x)) else none

private theorem opposite_component_subset_at_large_partner {V : Type*} [LinearOrder V] [Fintype V]
    {p w : ℕ} {rows : Fin p → List V} {partner : Fin p → V → Fin p}
    (pure : SinglePartnerLargeOppositeComponents rows w partner) {i j : Fin p} {x y : V}
    (fwd : Before rows i x y) (bwd : Before rows j y x)
    (large : w < (shortReturnRowComponent rows 4 i x).card) :
    shortReturnRowComponent rows 4 i x ⊆ shortReturnRowComponent rows 4 j x := by
  let G := shortReturnRowGraph rows 4 i
  let H := shortReturnRowGraph rows 4 j
  have chosen := pure fwd bwd large
  have transfer {v : V} (path : Reach G x v) : v ∈ rows j ∧ Reach H x v := by
    induction path with
    | refl => exact ⟨bwd.2.1,.refl⟩
    | @tail u v prev edge mapped =>
      have uLabel : componentLabel (shortReturnRowGraph rows 4 i) x =
          componentLabel (shortReturnRowGraph rows 4 i) u := oppositeRowLabel_eq_of_reach prev
      have vLabel : componentLabel (shortReturnRowGraph rows 4 i) x =
          componentLabel (shortReturnRowGraph rows 4 i) v :=
        oppositeRowLabel_eq_of_reach (prev.tail edge)
      rcases shortReturnRowGraph_edge.mp edge with ⟨forward,returnPath⟩ | ⟨forward,returnPath⟩
      · obtain ⟨k, reverseStep⟩ := opposite_of_reaches_backward forward returnPath
        have atU : w < (shortReturnRowComponent rows 4 i u).card := by
          simpa only [shortReturnRowComponent,linkedGroupComponent,← uLabel] using large
        have eq : k = j := (pure forward reverseStep atU).symm.trans (uLabel ▸ chosen)
        have other : Before rows j v u := eq ▸ reverseStep
        have shifted : Edge H u v := shortReturnRowGraph_edge.mpr
          (Or.inr ⟨other,opposite_reaches_backward forward⟩)
        exact ⟨other.1,mapped.2.tail shifted⟩
      · obtain ⟨k, reverseStep⟩ := opposite_of_reaches_backward forward returnPath
        have atV : w < (shortReturnRowComponent rows 4 i v).card := by
          simpa only [shortReturnRowComponent,linkedGroupComponent,← vLabel] using large
        have eq : k = j := (pure forward reverseStep atV).symm.trans (vLabel ▸ chosen)
        have other : Before rows j u v := eq ▸ reverseStep
        have shifted : Edge H u v := shortReturnRowGraph_edge.mpr
          (Or.inl ⟨other,opposite_reaches_backward forward⟩)
        exact ⟨other.2.1,mapped.2.tail shifted⟩
  intro v on
  have same : componentLabel G v = componentLabel G x := (mem_filter.mp on).2
  have moved := transfer (componentLabel_eq.mp same).2
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr moved.1,(oppositeRowLabel_eq_of_reach moved.2).symm⟩

/-- A large single-partner component appears at the same size on both
sides. Thus marking just the large components synchronizes each opposite
comparison, while unmarked incidences have width-bounded components. -/
theorem markedOppositeCohorts_of_single_partner_large_components {V : Type*}
    [LinearOrder V] [Fintype V] {p w : ℕ} {rows : Fin p → List V} {partner : Fin p → V → Fin p}
    (pure : SinglePartnerLargeOppositeComponents rows w partner) :
    MarkedOppositeCohorts rows (markLargeOppositeComponents rows w partner) := by
  intro i j x y fwd bwd
  let G := shortReturnRowGraph rows 4 i
  let H := shortReturnRowGraph rows 4 j
  have iEdge : Edge G x y := shortReturnRowGraph_edge.mpr
    (Or.inl ⟨fwd,opposite_reaches_backward bwd⟩)
  have jEdge : Edge H y x := shortReturnRowGraph_edge.mpr
    (Or.inl ⟨bwd,opposite_reaches_backward fwd⟩)
  have iLabel := oppositeRowLabel_eq_of_reach (Relation.ReflTransGen.single iEdge)
  have jLabel := oppositeRowLabel_eq_of_reach (Relation.ReflTransGen.single jEdge)
  have iC : shortReturnRowComponent rows 4 i x = shortReturnRowComponent rows 4 i y := by
    simp only [shortReturnRowComponent,linkedGroupComponent,iLabel]
  have jC : shortReturnRowComponent rows 4 j y = shortReturnRowComponent rows 4 j x := by
    simp only [shortReturnRowComponent,linkedGroupComponent,jLabel]
  by_cases hi : w < (shortReturnRowComponent rows 4 i x).card
  · have hjX := hi.trans_le (card_le_card (opposite_component_subset_at_large_partner pure fwd bwd hi))
    have hj : w < (shortReturnRowComponent rows 4 j y).card := jC.symm ▸ hjX
    have iMate := pure fwd bwd hi
    have jMate := pure bwd fwd hj
    exact Or.inr (by simp [markLargeOppositeComponents,hi,hj,← iC,← jC,← iLabel,← jLabel,iMate,jMate])
  · have hj : ¬ w < (shortReturnRowComponent rows 4 j y).card := by
      intro big
      have next := big.trans_le (card_le_card (opposite_component_subset_at_large_partner pure bwd fwd big))
      exact hi (iC.symm ▸ next)
    exact Or.inl (by simp [markLargeOppositeComponents,hi,hj,← iC,← jC])

/-- It suffices to check that any component wider than the original length
cap has a single opposite partner. Short components may have several. -/
theorem regularization_list_frozen_half_five_of_single_partner_large_components
    {n p M : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M)
    (partner : Fin p → Fin n → Fin p)
    (pure : SinglePartnerLargeOppositeComponents rows (4*M/p) partner)
    (room : 3*M+4*highDegreeBranchingCount rows (4*M/n) ≤ 4*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_marked_opposite_cohorts_and_high_degree_branching
    rows simple free hn hp dense long upper (markLargeOppositeComponents rows (4*M/p) partner)
    (markedOppositeCohorts_of_single_partner_large_components pure) _ room
  intro i x _ unmarked
  by_contra! large
  simp [markLargeOppositeComponents, large] at unmarked

section

variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
variable {rows : Fin p → List V} {mate : Fin p → V → Option (Fin p)}

/-- The mark is constant on every direct-opposite component. -/
theorem MarkedOppositeCohorts.eq_of_component
    (matched : MarkedOppositeCohorts rows mate) {i : Fin p} {x y : V}
    (on : x ∈ shortReturnRowComponent rows 4 i y) : mate i x = mate i y := by
  have same {u v : V} (forward : Before rows i u v)
      (backward : v ∈ reachIn (listPiecePrecedenceGraph rows) u 1) : mate i u = mate i v := by
    obtain ⟨j,reverseStep⟩ := opposite_of_reaches_backward forward backward
    rcases matched forward reverseStep with ⟨uMark,vMark,_,_⟩ | ⟨uMark,vMark,_,_⟩
    · exact uMark.trans vMark.symm
    · exact uMark.trans vMark.symm
  have path : Reach (shortReturnRowGraph rows 4 i) x y :=
    (componentLabel_eq.mp (mem_filter.mp on).2).1
  clear on
  induction path with
  | refl => rfl
  | tail _ edge previous =>
    rcases shortReturnRowGraph_edge.mp edge with ⟨forward,backward⟩ | ⟨forward,backward⟩
    · exact previous.trans (same forward backward)
    · exact previous.trans (same forward backward).symm

end

section

variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
variable {rows : Fin p → List V}

private theorem own_opp_component {i : Fin p} {x : V} (on : x ∈ rows i) :
    x ∈ shortReturnRowComponent rows 4 i x :=
  mem_filter.mpr ⟨List.mem_toFinset.mpr on,rfl⟩

/-- An opposite cohort is reciprocal when each component uses only
the other row as an opposite partner. -/
def ReciprocalOppositeCohort (rows : Fin p → List V) (i j : Fin p) (x : V) : Prop :=
  OppositeAtVertex rows x i j ∧
  (∀ ⦃u v k⦄, u ∈ shortReturnRowComponent rows 4 i x →
    Before rows i u v → Before rows k v u → k = j) ∧
  (∀ ⦃u v k⦄, u ∈ shortReturnRowComponent rows 4 j x →
    Before rows j u v → Before rows k v u → k = i)

private theorem reciprocalOppositeCohort_symm {i j : Fin p} {x : V}
    (pair : ReciprocalOppositeCohort rows i j x) : ReciprocalOppositeCohort rows j i x :=
  ⟨pair.1.symm, pair.2.2, pair.2.1⟩

private theorem oppositeComponent_eq_of_edge {i : Fin p} {x y : V}
    (edge : Edge (shortReturnRowGraph rows 4 i) x y) :
    shortReturnRowComponent rows 4 i x = shortReturnRowComponent rows 4 i y := by
  have same := oppositeRowLabel_eq_of_reach (Relation.ReflTransGen.single edge)
  simp only [shortReturnRowComponent,linkedGroupComponent,same]

private theorem reciprocalOppositeCohort_of_opposite {i j : Fin p} {x y : V}
    (fwd : Before rows i x y) (bwd : Before rows j y x)
    (pair : ReciprocalOppositeCohort rows i j x) : ReciprocalOppositeCohort rows i j y := by
  have iEdge : Edge (shortReturnRowGraph rows 4 i) x y :=
    shortReturnRowGraph_edge.mpr (Or.inl ⟨fwd,opposite_reaches_backward bwd⟩)
  have jEdge : Edge (shortReturnRowGraph rows 4 j) y x :=
    shortReturnRowGraph_edge.mpr (Or.inl ⟨bwd,opposite_reaches_backward fwd⟩)
  have iC := oppositeComponent_eq_of_edge iEdge
  have jC := (oppositeComponent_eq_of_edge jEdge).symm
  refine ⟨⟨x,Or.inr ⟨bwd,fwd⟩⟩,?_,?_⟩
  · exact iC ▸ pair.2.1
  · exact jC ▸ pair.2.2

/-- Automatically mark every reciprocal opposite component. -/
noncomputable def markReciprocalOppositeCohorts (rows : Fin p → List V)
    (i : Fin p) (x : V) : Option (Fin p) := by
  classical
  exact if h : ∃ j, ReciprocalOppositeCohort rows i j x then some (Classical.choose h) else none

open Classical in
private theorem markReciprocalOppositeCohorts_at_opposite {i j : Fin p} {x : V}
    (edge : OppositeAtVertex rows x i j) :
    markReciprocalOppositeCohorts rows i x =
      (if ReciprocalOppositeCohort rows i j x then some j else none) := by
  classical
  have eq {k} (candidate : ReciprocalOppositeCohort rows i k x) : k = j :=
    by
      rcases edge with ⟨y,⟨fwd,bwd⟩ | ⟨bwd,fwd⟩⟩
      · exact (candidate.2.1 (own_opp_component fwd.1) fwd bwd).symm
      · have edge : Edge (shortReturnRowGraph rows 4 i) y x :=
          shortReturnRowGraph_edge.mpr (Or.inl ⟨fwd,opposite_reaches_backward bwd⟩)
        have on := oppositeComponent_eq_of_edge edge ▸ own_opp_component fwd.1
        exact (candidate.2.1 on fwd bwd).symm
  by_cases h : ∃ k, ReciprocalOppositeCohort rows i k x
  · have chosen := Classical.choose_spec h
    have same := eq chosen
    have pair : ReciprocalOppositeCohort rows i j x := same ▸ chosen
    simp [markReciprocalOppositeCohorts,h,same,pair]
  · have rejected : ¬ ReciprocalOppositeCohort rows i j x := fun pair => h ⟨j,pair⟩
    simp [markReciprocalOppositeCohorts,h,rejected]

/-- The selected reciprocal cohorts satisfy the four-incidence
compatibility required for aligned cuts. -/
theorem markedOppositeCohorts_markReciprocalOppositeCohorts (rows : Fin p → List V) :
    MarkedOppositeCohorts rows (markReciprocalOppositeCohorts rows) := by
  classical
  intro i j x y fwd bwd
  have iX := markReciprocalOppositeCohorts_at_opposite (⟨y,Or.inl ⟨fwd,bwd⟩⟩ : OppositeAtVertex rows x i j)
  have iY := markReciprocalOppositeCohorts_at_opposite (⟨x,Or.inr ⟨bwd,fwd⟩⟩ : OppositeAtVertex rows y i j)
  have jX := markReciprocalOppositeCohorts_at_opposite (⟨y,Or.inr ⟨fwd,bwd⟩⟩ : OppositeAtVertex rows x j i)
  have jY := markReciprocalOppositeCohorts_at_opposite (⟨x,Or.inl ⟨bwd,fwd⟩⟩ : OppositeAtVertex rows y j i)
  by_cases h : ReciprocalOppositeCohort rows i j x
  · have atY := reciprocalOppositeCohort_of_opposite fwd bwd h
    exact Or.inr ⟨by simpa [h] using iX, by simpa [atY] using iY,
      by simpa [reciprocalOppositeCohort_symm h] using jX,
      by simpa [reciprocalOppositeCohort_symm atY] using jY⟩
  · have noJX : ¬ ReciprocalOppositeCohort rows j i x := fun h' => h (reciprocalOppositeCohort_symm h')
    have noJY : ¬ ReciprocalOppositeCohort rows j i y := fun h' =>
      noJX (reciprocalOppositeCohort_of_opposite bwd fwd h')
    have noIY : ¬ ReciprocalOppositeCohort rows i j y := fun h' => noJY (reciprocalOppositeCohort_symm h')
    exact Or.inl ⟨by simpa [h] using iX,by simpa [noIY] using iY,
      by simpa [noJX] using jX,by simpa [noJY] using jY⟩

/-- Any compatible marking of an actual opposite pair is selected by
the automatic rule. Hence its unmarked set omits only components that
cannot be protected by this synchronization scheme, apart from isolated vertices. -/
theorem MarkedOppositeCohorts.reciprocal_of_marked {mate : Fin p → V → Option (Fin p)}
    (matched : MarkedOppositeCohorts rows mate) {i j : Fin p} {x y : V}
    (fwd : Before rows i x y) (bwd : Before rows j y x) (marked : mate i x = some j) :
    ReciprocalOppositeCohort rows i j x := by
  have mJ : mate j x = some i := by
    rcases matched fwd bwd with ⟨none,_,_,_⟩ | ⟨_,_,q,_⟩
    · simp [none] at marked
    · exact q
  refine ⟨⟨y,Or.inl ⟨fwd,bwd⟩⟩,?_,?_⟩
  · intro u v k on forward backward
    have uMark := (matched.eq_of_component on).trans marked
    rcases matched forward backward with ⟨none,_,_,_⟩ | ⟨some,_,_,_⟩
    · simp [none] at uMark
    · exact Option.some.inj (some.symm.trans uMark)
  · intro u v k on forward backward
    have uMark := (matched.eq_of_component on).trans mJ
    rcases matched forward backward with ⟨none,_,_,_⟩ | ⟨some,_,_,_⟩
    · simp [none] at uMark
    · exact Option.some.inj (some.symm.trans uMark)

end


private theorem oppositeRowGraph_edge_partner {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
    {rows : Fin p → List V} {i : Fin p} {x y : V}
    (edge : Edge (shortReturnRowGraph rows 4 i) x y) :
    ∃ j, OppositeAtVertex rows x i j ∧ OppositeAtVertex rows y i j := by
  rcases shortReturnRowGraph_edge.mp edge with ⟨forward,reverse⟩ | ⟨forward,reverse⟩
  · obtain ⟨j,backward⟩ := opposite_of_reaches_backward forward reverse
    exact ⟨j,⟨y,Or.inl ⟨forward,backward⟩⟩,⟨x,Or.inr ⟨backward,forward⟩⟩⟩
  · obtain ⟨j,backward⟩ := opposite_of_reaches_backward forward reverse
    exact ⟨j,⟨y,Or.inr ⟨backward,forward⟩⟩,⟨x,Or.inl ⟨forward,backward⟩⟩⟩

/-- If no vertex in an overlong component has two opposite partners,
the one partner is constant throughout that component. -/
theorem singlePartnerLargeOppositeComponents_of_local_uniqueness
    {V : Type*} [LinearOrder V] [Fintype V] {p w : ℕ} (rows : Fin p → List V)
    (unique : ∀ i x, w < (shortReturnRowComponent rows 4 i x).card →
      ∀ ⦃j k⦄, OppositeAtVertex rows x i j → OppositeAtVertex rows x i k → j = k) :
    ∃ partner, SinglePartnerLargeOppositeComponents rows w partner := by
  classical
  let meets (i : Fin p) (label : V) (j : Fin p) := ∃ x,
    componentLabel (shortReturnRowGraph rows 4 i) x = label ∧ OppositeAtVertex rows x i j
  let partner (i : Fin p) (label : V) :=
    if h : ∃ j, meets i label j then h.choose else i
  refine ⟨partner, ?_⟩
  intro i j x y forward backward large
  let G := shortReturnRowGraph rows 4 i
  let label := componentLabel G x
  have start : OppositeAtVertex rows x i j := ⟨y,Or.inl ⟨forward,backward⟩⟩
  have active : ∃ k, meets i label k := ⟨j,x,rfl,start⟩
  have propagate {z : V} (path : Reach G x z) : OppositeAtVertex rows z i j := by
    induction path with
    | refl => exact start
    | @tail u v path edge prev =>
      have equal := oppositeRowLabel_eq_of_reach path
      have wide : w < (shortReturnRowComponent rows 4 i u).card := by
        simpa only [shortReturnRowComponent,linkedGroupComponent,← equal] using large
      obtain ⟨k,left,right⟩ := oppositeRowGraph_edge_partner edge
      have same := unique i _ wide prev left
      exact same.symm ▸ right
  obtain ⟨z,zLabel,zMate⟩ := active.choose_spec
  have path : Reach G x z := (componentLabel_eq.mp zLabel.symm).1
  have wide : w < (shortReturnRowComponent rows 4 i z).card := by
    simpa only [shortReturnRowComponent,linkedGroupComponent,zLabel] using large
  have eq := unique i z wide zMate (propagate path)
  change partner i label = j
  rwa [show partner i label = active.choose from dite_eq_left active]

end OnlineReachabilityPreservers
