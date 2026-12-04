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
  classical
  let order (i : Fin p) := pairedWidthRow (rows i) (rows (mate i))
  let block (i : Fin p) (x : V) := (order i).idxOf x/w
  let direct (i : Fin p) (x y : V) := Before rows i x y ∧ y ∈ reachIn (listPiecePrecedenceGraph rows) x 1
  let linked (i : Fin p) (x y : V) :=
    if i ∈ marked then x ∈ rows i ∧ y ∈ rows i ∧ block i x = block i y else direct i x y
  have fixed (i : Fin p) (k : ℕ) :
      ((rows i).toFinset.filter (fun x => block i x = k)) = (localPathBlock (order i) w k).toFinset := by
    ext x
    simp only [mem_filter,List.mem_toFinset,mem_localPathBlock,order,pairedWidthRow_mem,block]
  have boundedGroups (i : Fin p) : ∃ groups, CappedPathPartition (rows i).toFinset (linked i) w groups := by
    by_cases chosen : i ∈ marked
    · apply CappedPathPartition.of_labels _ _ (block i) _
      · intro k
        rw [fixed]
        exact (List.toFinset_card_le _).trans
          (localPathBlock_length _ (pairedWidthRow_simple _ _) positive k)
      · intro x y h
        simp only [linked,chosen,ite_eq_left] at h
        exact ⟨List.mem_toFinset.mpr h.1,List.mem_toFinset.mpr h.2.1,h.2.2⟩
    · have test := cappedPathPartition_iff_component_room (rows i).toFinset (direct i)
        (shortReturnRowGraph rows 4 i) w (fun {_ _} => shortReturnRowGraph_edge)
        (fun {_ _} ⟨forward,_⟩ => ⟨List.mem_toFinset.mpr forward.1,List.mem_toFinset.mpr forward.2.1⟩)
      simpa [linked,chosen] using
        test.mpr (fun x member => room i chosen x (List.mem_toFinset.mp member))
  refine split_of_capped_path_partitions_preserving_with_width simple linked boundedGroups
    (fun _ pieces => HalfBridgeFree (Before pieces) 5) ?_
  intro sizes pieces pieceSimple pieceWidth members covers steps apart together
  let J := Σₗ i : Fin p, Fin (sizes i)
  have mono : Monotone (fun i : J => i.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  have rigid {i : J} {x y : V} (markedI : i.fst ∈ marked)
      (left : x ∈ pieces i) (right : y ∈ pieces i) : block i.fst x = block i.fst y := by
    have earlier {u v : V} (onU : u ∈ pieces i) (onV : v ∈ pieces i)
        (lt : block i.fst u < block i.fst v) : False := by
      have oldV : v ∈ order i.fst := (pairedWidthRow_mem _ _ _).mpr (members onV)
      have rank := List.idxOf_lt_length_of_mem oldV
      have blockCap : block i.fst v ≤ (order i.fst).length/w :=
        Nat.div_le_div_right rank.le
      let chunk := (localPathBlock (order i.fst) w (block i.fst u)).toFinset
      have full : chunk.card = w :=
        full_local_block_card _ (pairedWidthRow_simple _ _) positive (lt.trans_le blockCap)
      have sub : chunk ⊆ (pieces i).toFinset := by
        intro z zOn
        have ob := mem_localPathBlock.mp (List.mem_toFinset.mp zOn)
        have zr : z ∈ rows i.fst := (pairedWidthRow_mem _ _ _).mp ob.1
        obtain ⟨j,atJ,onJ⟩ := covers zr
        have edge : linked i.fst u z := by
          simp only [linked,markedI,ite_eq_left]
          exact ⟨members onU,zr,ob.2.symm⟩
        have eq := together atJ.symm onU onJ edge
        exact List.mem_toFinset.mpr (eq.symm ▸ onJ)
      have proper : chunk ⊂ (pieces i).toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
        intro eq
        have on := mem_localPathBlock.mp (List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr onV))
        exact lt.ne on.2.symm
      have overflow := card_lt_card proper
      rw [full,List.toFinset_card_of_nodup (pieceSimple i)] at overflow
      exact (not_lt_of_ge (pieceWidth i)) overflow
    rcases lt_trichotomy (block i.fst x) (block i.fst y) with less | eq | greater
    · exact (earlier left right less).elim
    · exact eq
    · exact (earlier right left greater).elim
  have align {i j : Fin p} {x y : V}
      (forward : Before rows i x y) (backward : Before rows j y x)
      (on : ∃ a : J, a.fst = i ∧ x ∈ pieces a ∧ y ∈ pieces a) :
      ∃ b : J, b.fst = j ∧ y ∈ pieces b ∧ x ∈ pieces b := by
    obtain ⟨a,atA,onX,onY⟩ := on
    obtain ⟨b,atB,thereY⟩ := covers backward.1
    obtain ⟨c,atC,thereX⟩ := covers backward.2.1
    have contact : linked j y x := by
      by_cases selected : j ∈ marked
      · obtain ⟨jMate, iMarked⟩ := matched selected backward forward
        have iMate := (matched iMarked forward backward).1
        have sameX : block i x = block j x := by
          simp only [block,order,iMate,jMate,pairedWidthRow_idxOf_eq forward.1 backward.2.1]
        have sameY : block i y = block j y := by
          simp only [block,order,iMate,jMate,pairedWidthRow_idxOf_eq forward.2.1 backward.1]
        have eq : block i x = block i y := atA ▸ rigid (atA ▸ iMarked) onX onY
        simp only [linked,selected,ite_eq_left]
        exact ⟨backward.1,backward.2.1,sameY.symm.trans (eq.symm.trans sameX)⟩
      · simp [linked,selected]
        exact ⟨backward,opposite_reaches_backward forward⟩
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
  apply regularization_list_frozen_half_five_of_high_degree_branching_using rows simple free
    hn hp dense long upper room
  intro sizes copies copySimple copyFree projectSub
  let W := Σₗ v : Fin n, Fin (sizes v)
  let project (v : W) := v.fst
  have lifts {i : Fin p} {x y : W} (step : Before copies i x y) : Before rows i (project x) (project y) :=
    listBefore_of_sublist (simple i) (projectSub i)
      (listBefore_map project ((projectSub i).nodup (simple i)) step)
  have copyMatched := matched.of_project project (fun {_ _ _} step => lifts step)
  refine split_half_five_of_marked_opposite_partners copySimple copyFree
    (four_average_width hp long).1 marked mate copyMatched ?_
  intro i unmarked x on
  have original := (projectSub i).subset (List.mem_map_of_mem (f := project) on)
  exact (shortReturnRowComponent_card_le_project_sublist project simple projectSub 4 i x).trans
    (componentCap i unmarked (project x) original)

end OnlineReachabilityPreservers
