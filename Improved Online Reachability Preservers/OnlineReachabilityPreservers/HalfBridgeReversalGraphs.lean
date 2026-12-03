import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Basic
import OnlineReachabilityPreservers.HalfBridgePairGroups
import OnlineReachabilityPreservers.CyclicIntersections
import OnlineReachabilityPreservers.OppositeIntersectionPruning

/-! Arbitrary row reversal graphs under all-size half-bridge exclusion. -/

namespace OnlineReachabilityPreservers

variable {I : Type*} [LinearOrder I] [Fintype I]

/-- One group for each edge, recorded by its smaller and larger rows. -/
abbrev RowReversalGroup (G : SimpleGraph I) :=
  {pair : I ×ₗ I // (ofLex pair).1<(ofLex pair).2 ∧ G.Adj (ofLex pair).1 (ofLex pair).2}

/-- The original vertices consist of a fixed number of copies per group. -/
abbrev RowReversalVertex (G : SimpleGraph I) (copies : ℕ) := RowReversalGroup G ×ₗ Fin copies

private def rowReversalGroupOf {G : SimpleGraph I} {copies : ℕ} (v : RowReversalVertex G copies) : I × I :=
  ofLex (ofLex v).1.val

private def rowReversalIncludes {G : SimpleGraph I} {copies : ℕ}
    (row : I) (v : RowReversalVertex G copies) : Prop :=
  row=(rowReversalGroupOf v).1 ∨ row=(rowReversalGroupOf v).2

private def rowReversalRank {G : SimpleGraph I} {copies : ℕ}
    (row : I) (v : RowReversalVertex G copies) : RowReversalVertex G copies :=
  toLex ((ofLex v).1,if row=(rowReversalGroupOf v).1 then (ofLex v).2 else (ofLex v).2.rev)

omit [Fintype I] in
private theorem rowReversalRank_group {G : SimpleGraph I} {copies : ℕ}
    (row : I) (v : RowReversalVertex G copies) : rowReversalGroupOf (rowReversalRank row v)=rowReversalGroupOf v := rfl

omit [Fintype I] in
private theorem rowReversalRank_involutive {G : SimpleGraph I} {copies : ℕ} (row : I) :
    Function.Involutive (@rowReversalRank I _ G copies row) := by
  intro v
  apply (ofLex : RowReversalVertex G copies ≃ RowReversalGroup G × Fin copies).injective
  apply Prod.ext
  · rfl
  · change (if row=(rowReversalGroupOf (rowReversalRank row v)).1 then (ofLex (rowReversalRank row v)).2
      else (ofLex (rowReversalRank row v)).2.rev)=(ofLex v).2
    rw [rowReversalRank_group]
    by_cases lower : row=(rowReversalGroupOf v).1
    · rw [ite_eq_left lower]
      change (if row=(rowReversalGroupOf v).1 then (ofLex v).2 else (ofLex v).2.rev)=(ofLex v).2
      rw [ite_eq_left lower]
    · rw [ite_eq_right lower]
      change (if row=(rowReversalGroupOf v).1 then (ofLex v).2 else (ofLex v).2.rev).rev=(ofLex v).2
      rw [ite_eq_right lower,Fin.rev_rev]

private noncomputable def rowReversalItems (G : SimpleGraph I) (copies : ℕ) (row : I) :
    Finset (RowReversalVertex G copies) := by
  classical
  exact Finset.univ.filter (rowReversalIncludes row)

/-- The two endpoint rows list the same block in opposite orders, sorting the blocks by endpoint pair. -/
noncomputable def rowReversalPaths (G : SimpleGraph I) (copies : ℕ) (row : I) : List (RowReversalVertex G copies) :=
  (rowReversalItems G copies row).sort |>.map (rowReversalRank row)

private theorem mem_rowReversalItems {G : SimpleGraph I} {copies : ℕ} {row : I} {v : RowReversalVertex G copies} :
    v∈rowReversalItems G copies row ↔ rowReversalIncludes row v := by
  classical
  simp [rowReversalItems]

private theorem mem_rowReversalPaths {G : SimpleGraph I} {copies : ℕ} {row : I} {v : RowReversalVertex G copies} :
    v∈rowReversalPaths G copies row ↔ rowReversalIncludes row v := by
  unfold rowReversalPaths
  rw [List.mem_map]
  constructor
  · rintro ⟨rank,h,rfl⟩
    have on := mem_rowReversalItems.mp ((Finset.mem_sort _).mp h)
    simpa only [rowReversalIncludes,rowReversalRank_group] using on
  · intro on
    refine ⟨rowReversalRank row v,(Finset.mem_sort _).mpr (mem_rowReversalItems.mpr ?_),
      rowReversalRank_involutive row v⟩
    simpa only [rowReversalIncludes,rowReversalRank_group] using on

private theorem rowReversalPaths_ascending (G : SimpleGraph I) (copies : ℕ) (row : I) :
    (rowReversalPaths G copies row).Pairwise (fun a b => rowReversalRank row a<rowReversalRank row b) := by
  unfold rowReversalPaths
  rw [List.pairwise_map]
  exact (Finset.sortedLT_sort (rowReversalItems G copies row)).pairwise.imp (fun {a b} smaller => by
    rw [rowReversalRank_involutive row a,rowReversalRank_involutive row b]
    exact smaller)

private theorem rowReversalBefore_rank {G : SimpleGraph I} {copies : ℕ} {row : I} {a b : RowReversalVertex G copies}
    (step : SourceAudit.BeforeIn (rowReversalPaths G copies) row a b) :
    rowReversalRank row a<rowReversalRank row b := by
  let _ : BEq (RowReversalVertex G copies) := instBEqOfDecidableEq
  let rows := rowReversalPaths G copies row
  have atA : rows.idxOf a<rows.length := List.idxOf_lt_length_of_mem step.1
  have atB : rows.idxOf b<rows.length := List.idxOf_lt_length_of_mem step.2.1
  have less := List.pairwise_iff_getElem.mp (rowReversalPaths_ascending G copies row)
    (rows.idxOf a) (rows.idxOf b) atA atB step.2.2
  rwa [List.getElem_idxOf atA,List.getElem_idxOf atB] at less

private theorem rowReversalBefore_of_rank {G : SimpleGraph I} {copies : ℕ} {row : I}
    {a b : RowReversalVertex G copies} (onA : rowReversalIncludes row a) (onB : rowReversalIncludes row b)
    (earlier : rowReversalRank row a<rowReversalRank row b) :
    SourceAudit.BeforeIn (rowReversalPaths G copies) row a b := by
  have apart : a≠b := fun equal => earlier.ne (congrArg (rowReversalRank row) equal)
  rcases listBefore_total (mem_rowReversalPaths.mpr onA) (mem_rowReversalPaths.mpr onB) apart with ab | ba
  · exact ab
  · exact (earlier.not_gt (rowReversalBefore_rank ba)).elim

private theorem rowReversalBefore_sameGroup {G : SimpleGraph I} {copies : ℕ}
    {row : I} {a b : RowReversalVertex G copies} (same : rowReversalGroupOf a=rowReversalGroupOf b)
    (step : SourceAudit.BeforeIn (rowReversalPaths G copies) row a b) :
    if row=(rowReversalGroupOf a).1 then (ofLex a).2<(ofLex b).2 else (ofLex b).2<(ofLex a).2 := by
  have groupEq : (ofLex a).1=(ofLex b).1 := Subtype.ext (congrArg toLex same)
  have order := rowReversalBefore_rank step
  unfold rowReversalRank at order
  rw [← same] at order
  rcases Prod.Lex.toLex_lt_toLex.mp order with diff | ⟨_,inner⟩
  · exact (diff.ne groupEq).elim
  · by_cases lower : row=(rowReversalGroupOf a).1
    · simpa only [lower,ite_true] using inner
    · simpa only [ite_eq_right lower,Fin.rev_lt_rev] using inner

/-- Each row is a simple path order. -/
theorem rowReversalPaths_simple (G : SimpleGraph I) (copies : ℕ) (row : I) :
    (rowReversalPaths G copies row).Nodup :=
  (Finset.sort_nodup _ _).map (rowReversalRank_involutive row).injective

/-- The construction excludes half-bridges at every cutoff. -/
theorem rowReversalPaths_halfFree (G : SimpleGraph I) (copies cutoff : ℕ) :
    HalfBridgeFree (SourceAudit.BeforeIn (rowReversalPaths G copies)) cutoff := by
  apply halfBridgeFree_of_pair_group_order rowReversalGroupOf (fun v => (ofLex v).1.property.1) _ _ _ cutoff
  · intro row a b h
    exact ⟨mem_rowReversalPaths.mp h.1,mem_rowReversalPaths.mp h.2.1⟩
  · intro row a b h
    have before := rowReversalBefore_rank h
    unfold rowReversalRank at before
    rcases Prod.Lex.toLex_lt_toLex.mp before with less | ⟨same,_⟩
    · exact less.le
    · exact (congrArg Subtype.val same).le
  · intro a b x y distinct equal left right
    have aOwner := mem_rowReversalPaths.mp left.1
    have bOwner := mem_rowReversalPaths.mp right.1
    have first := rowReversalBefore_sameGroup equal left
    have second := rowReversalBefore_sameGroup equal right
    rcases aOwner with lower | upper <;> rcases bOwner with earlier | later
    · exact distinct (lower.trans earlier.symm)
    · have bNotLower : b≠(rowReversalGroupOf x).1 := fun h => distinct (lower.trans h.symm)
      rw [ite_eq_left lower] at first
      rw [ite_eq_right bNotLower] at second
      exact first.not_gt second
    · have aNotLower : a≠(rowReversalGroupOf x).1 := fun h => distinct (h.trans earlier.symm)
      rw [ite_eq_right aNotLower] at first
      rw [ite_eq_left earlier] at second
      exact first.not_gt second
    · exact distinct (upper.trans later.symm)

private theorem rowReversal_of_ordered_edge {G : SimpleGraph I} {copies : ℕ} (enough : 2≤copies)
    {a b : I} (ordered : a<b) (edge : G.Adj a b) :
    ∃ x y,SourceAudit.BeforeIn (rowReversalPaths G copies) a x y ∧
      SourceAudit.BeforeIn (rowReversalPaths G copies) b y x := by
  let group : RowReversalGroup G := ⟨toLex (a,b),ordered,edge⟩
  let zero : Fin copies := ⟨0,by omega⟩
  let one : Fin copies := ⟨1,by omega⟩
  let x : RowReversalVertex G copies := toLex (group,zero)
  let y : RowReversalVertex G copies := toLex (group,one)
  have positions : zero<one := by change 0<1; decide
  have aOrder : rowReversalRank a x<rowReversalRank a y := by
    unfold rowReversalRank
    change toLex (group,if a=a then zero else zero.rev)<toLex (group,if a=a then one else one.rev)
    simp only [ite_true]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,positions⟩)
  have bOrder : rowReversalRank b y<rowReversalRank b x := by
    unfold rowReversalRank
    change toLex (group,if b=a then one else one.rev)<toLex (group,if b=a then zero else zero.rev)
    simp only [ite_eq_right ordered.ne']
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,Fin.rev_lt_rev.mpr positions⟩)
  exact ⟨x,y,rowReversalBefore_of_rank (row := a) (a := x) (b := y) (Or.inl rfl) (Or.inl rfl) aOrder,
    rowReversalBefore_of_rank (row := b) (a := y) (b := x) (Or.inr rfl) (Or.inr rfl) bOrder⟩

private theorem rowReversalOwners_adj {G : SimpleGraph I} {copies : ℕ} {a b : I}
    {v : RowReversalVertex G copies} (distinct : a≠b)
    (onA : v∈rowReversalPaths G copies a) (onB : v∈rowReversalPaths G copies b) : G.Adj a b := by
  have edge := (ofLex v).1.property.2
  rcases mem_rowReversalPaths.mp onA with low | high <;> rcases mem_rowReversalPaths.mp onB with low' | high'
  · exact (distinct (low.trans low'.symm)).elim
  · exact low.symm ▸ high'.symm ▸ edge
  · exact high.symm ▸ low'.symm ▸ edge.symm
  · exact (distinct (high.trans high'.symm)).elim

/-- The rows share a reversed comparison exactly on the edges of the given graph. -/
theorem rowReversalPaths_reverse_iff (G : SimpleGraph I) {copies : ℕ} (enough : 2≤copies) (a b : I) :
    (∃ x y,SourceAudit.BeforeIn (rowReversalPaths G copies) a x y ∧
      SourceAudit.BeforeIn (rowReversalPaths G copies) b y x) ↔ G.Adj a b := by
  constructor
  · rintro ⟨x,y,ab,ba⟩
    have distinct : a≠b := by
      intro same
      subst b
      exact (rowReversalBefore_rank ab).not_gt (rowReversalBefore_rank ba)
    exact rowReversalOwners_adj distinct ab.1 ba.2.1
  · intro edge
    rcases lt_or_gt_of_ne edge.ne with before | after
    · exact rowReversal_of_ordered_edge enough before edge
    · obtain ⟨x,y,ab,ba⟩ := rowReversal_of_ordered_edge enough after edge.symm
      exact ⟨y,x,ba,ab⟩


private theorem rowReversalPaths_bridge_rows {G : SimpleGraph I} {copies k : ℕ}
    (bridge : Bridge (SourceAudit.BeforeIn (rowReversalPaths G copies)) (k+1)) :
    let rows : Fin (k+3) → I := Fin.cons bridge.river bridge.arc
    Function.Injective rows ∧
      (∀ i : Fin (k+2), G.Adj (rows i.castSucc) (rows i.succ)) ∧
      G.Adj (rows (Fin.last (k+2))) (rows 0) := by
  intro rows
  refine ⟨Fin.cons_injective_of_injective ?_ bridge.distinctArcs, ?_, ?_⟩
  · rintro ⟨i,equal⟩
    exact bridge.river_ne_arc i equal.symm
  · intro i
    cases i using Fin.cases with
    | zero =>
      change G.Adj (rows 0) (rows (0 : Fin (k+2)).succ)
      simpa only [rows,Fin.cons_zero,Fin.cons_succ] using
        rowReversalOwners_adj (bridge.river_ne_arc 0) bridge.riverStep.1 (bridge.arcStep 0).1
    | succ i =>
      rw [Fin.castSucc_succ]
      simp only [rows,Fin.cons_succ]
      exact rowReversalOwners_adj (fun same => Fin.castSucc_lt_succ.ne (bridge.distinctArcs same))
        (bridge.arcStep i.castSucc).2.1 (bridge.arcStep i.succ).1
  · rw [← Fin.succ_last]
    simpa only [rows,Fin.cons_succ,Fin.cons_zero] using
      rowReversalOwners_adj (bridge.river_ne_arc (Fin.last (k+1))).symm
        (bridge.arcStep (Fin.last (k+1))).2.1 bridge.riverStep.2.1

/-- A full bridge with at least three rows gives a simple cycle in the graph of row pairs. -/
theorem rowReversalPaths_bridge_gives_cycle {G : SimpleGraph I} {copies k : ℕ}
    (bridge : Bridge (SourceAudit.BeforeIn (rowReversalPaths G copies)) (k+1)) :
    ∃ rows : Fin (k+3) → I, Function.Injective rows ∧
      (∀ i : Fin (k+2), G.Adj (rows i.castSucc) (rows i.succ)) ∧
      G.Adj (rows (Fin.last (k+2))) (rows 0) := by
  exact ⟨Fin.cons bridge.river bridge.arc,rowReversalPaths_bridge_rows bridge⟩

private theorem rowReversalPaths_no_two (G : SimpleGraph I) (copies : ℕ) :
    IsEmpty (Bridge (SourceAudit.BeforeIn (rowReversalPaths G copies)) 0) := by
  refine ⟨fun bridge => ?_⟩
  have last : (Fin.last 0 : Fin 1)=0 := rfl
  have apart := bridge.river_ne_arc 0
  rcases lt_or_gt_of_ne apart with earlier | later
  · let swapped : Bridge (SourceAudit.BeforeIn (rowReversalPaths G copies)) 0 := {
      vertex := bridge.vertex
      arc := fun _ => bridge.river
      river := bridge.arc 0
      distinctVertices := bridge.distinctVertices
      distinctArcs := fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm
      river_ne_arc := fun _ => apart.symm
      riverStep := bridge.arcStep 0
      arcStep := fun i => by
        have first : i=0 := Fin.eq_zero i
        subst i
        exact bridge.riverStep
    }
    exact rowReversalPaths_halfFree G copies 2 le_rfl swapped earlier
  · exact rowReversalPaths_halfFree G copies 2 le_rfl bridge (last.symm ▸ later)

/-- Short-cycle exclusion in the row graph gives full bridge exclusion at the same cutoff. -/
theorem rowReversalPaths_bridgeFree_of_row_cycles (G : SimpleGraph I) (copies cutoff : ℕ)
    (noCycle : ∀ k : ℕ, k+3≤cutoff → ∀ rows : Fin (k+3) → I, Function.Injective rows →
      (∀ i : Fin (k+2), G.Adj (rows i.castSucc) (rows i.succ)) →
      ¬ G.Adj (rows (Fin.last (k+2))) (rows 0)) :
    BridgeFree (SourceAudit.BeforeIn (rowReversalPaths G copies)) cutoff := by
  intro k fits
  cases k with
  | zero => exact rowReversalPaths_no_two G copies
  | succ k =>
    refine ⟨fun bridge => ?_⟩
    obtain ⟨rows,distinct,chain,close⟩ := rowReversalPaths_bridge_gives_cycle bridge
    exact noCycle k fits rows distinct chain close

/-- A row with a neighbor is nonempty when the edge blocks have at least two copies. -/
theorem rowReversalPaths_ne_nil {G : SimpleGraph I} {copies : ℕ} (enough : 2≤copies)
    {a b : I} (edge : G.Adj a b) : rowReversalPaths G copies a≠[] := by
  obtain ⟨_,_,first,_⟩ := (rowReversalPaths_reverse_iff G enough a b).mpr edge
  exact List.ne_nil_of_mem first.1

/-- Different nonempty rows are different as vertex lists. -/
theorem rowReversalPaths_injOn_nonempty (G : SimpleGraph I) {copies : ℕ} (enough : 2≤copies) :
    Set.InjOn (rowReversalPaths G copies) {a | rowReversalPaths G copies a≠[]} := by
  intro a onA b _ equal
  by_contra apart
  obtain ⟨v,present⟩ := List.exists_mem_of_ne_nil _ onA
  have edge := rowReversalOwners_adj apart present (equal ▸ present)
  obtain ⟨x,y,forward,backward⟩ := (rowReversalPaths_reverse_iff G enough a b).mpr edge
  have sameRow : SourceAudit.BeforeIn (rowReversalPaths G copies) a y x := by
    simpa only [SourceAudit.BeforeIn, equal] using backward
  exact (rowReversalBefore_rank forward).not_gt (rowReversalBefore_rank sameRow)

private theorem rowReversalGroupOf_shared {G : SimpleGraph I} {copies : ℕ} {a b : I}
    {v : RowReversalVertex G copies} (apart : a≠b)
    (onA : v∈rowReversalPaths G copies a) (onB : v∈rowReversalPaths G copies b) :
    rowReversalGroupOf v=(min a b,max a b) := by
  have order : (rowReversalGroupOf v).1<(rowReversalGroupOf v).2 := (ofLex v).1.property.1
  rcases mem_rowReversalPaths.mp onA with low | high <;> rcases mem_rowReversalPaths.mp onB with low' | high'
  · exact (apart (low.trans low'.symm)).elim
  · rw [low,high',min_eq_left order.le,max_eq_right order.le]
  · rw [high,low',min_eq_right order.le,max_eq_left order.le]
  · exact (apart (high.trans high'.symm)).elim

/-- List the sorted endpoint pairs around a cycle, with the closing edge last. -/
def rowReversalCycleEdgePairs {steps : ℕ} (rows : Fin (steps+1) → I) :
    Fin (steps+1) → I ×ₗ I :=
  let pair (a b : I) := toLex (min a b,max a b)
  Fin.lastCases (pair (rows (Fin.last steps)) (rows 0)) (fun i => pair (rows i.castSucc) (rows i.succ))

private theorem rowReversalPaths_bridge_pair_groups {G : SimpleGraph I} {copies k : ℕ}
    (bridge : Bridge (SourceAudit.BeforeIn (rowReversalPaths G copies)) (k+1)) (i : Fin (k+3)) :
    rowReversalCycleEdgePairs (Fin.cons bridge.river bridge.arc) i=toLex (rowReversalGroupOf (bridge.vertex i)) := by
  unfold rowReversalCycleEdgePairs
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last,← Fin.succ_last,Fin.cons_succ,Fin.cons_zero]
    exact congrArg toLex (rowReversalGroupOf_shared (bridge.river_ne_arc (Fin.last (k+1))).symm
      (bridge.arcStep (Fin.last (k+1))).2.1 bridge.riverStep.2.1).symm
  | cast j =>
    rw [Fin.lastCases_castSucc]
    cases j using Fin.cases with
    | zero =>
      change toLex (min bridge.river (bridge.arc 0),max bridge.river (bridge.arc 0)) = _
      exact congrArg toLex (rowReversalGroupOf_shared (bridge.river_ne_arc 0)
        bridge.riverStep.1 (bridge.arcStep 0).1).symm
    | succ j =>
      simp only [Fin.castSucc_succ,Fin.cons_succ]
      exact congrArg toLex (rowReversalGroupOf_shared
        (fun same => Fin.castSucc_lt_succ.ne (bridge.distinctArcs same))
        (bridge.arcStep j.castSucc).2.1 (bridge.arcStep j.succ).1).symm

/-- The edge pairs on the row cycle of a bridge occur in nondecreasing lexicographic order. -/
theorem rowReversalPaths_bridge_gives_ordered_cycle {G : SimpleGraph I} {copies k : ℕ}
    (bridge : Bridge (SourceAudit.BeforeIn (rowReversalPaths G copies)) (k+1)) :
    ∃ rows : Fin (k+3) → I, Function.Injective rows ∧
      (∀ i : Fin (k+2), G.Adj (rows i.castSucc) (rows i.succ)) ∧
      G.Adj (rows (Fin.last (k+2))) (rows 0) ∧ Monotone (rowReversalCycleEdgePairs rows) := by
  let rows : Fin (k+3) → I := Fin.cons bridge.river bridge.arc
  obtain ⟨distinct,chain,close⟩ := rowReversalPaths_bridge_rows bridge
  refine ⟨rows,distinct,chain,close,?_⟩
  intro i j order
  rw [rowReversalPaths_bridge_pair_groups bridge i,rowReversalPaths_bridge_pair_groups bridge j]
  have increasing : Monotone (fun i => toLex (rowReversalGroupOf (bridge.vertex i))) :=
    Fin.monotone_iff_le_succ.mpr fun p => by
      have before := rowReversalBefore_rank (bridge.arcStep p)
      rcases Prod.Lex.toLex_lt_toLex.mp before with smaller | ⟨equal,_⟩
      · exact smaller.le
      · exact (congrArg Subtype.val equal).le
  exact increasing order

open Finset

open scoped Classical in
/-- Each constructed vertex contributes exactly two incidences. -/
theorem rowReversalPaths_total_length (G : SimpleGraph I) (copies : ℕ) :
    (∑ i, (rowReversalPaths G copies i).length)=2*Nat.card (RowReversalVertex G copies) := by
  classical
  let marks (i : I) := (rowReversalPaths G copies i).toFinset
  have owners (v : RowReversalVertex G copies) :
      occurrences marks v={(rowReversalGroupOf v).1,(rowReversalGroupOf v).2} := by
    ext i
    simp only [mem_occurrences,marks,List.mem_toFinset,mem_rowReversalPaths,rowReversalIncludes,
      mem_insert,mem_singleton]
  have two (v : RowReversalVertex G copies) : (occurrences marks v).card=2 := by
    have apart : (rowReversalGroupOf v).1≠(rowReversalGroupOf v).2 := (ofLex v).1.property.1.ne
    rw [owners,card_pair apart]
  calc
    _ = ∑ i, (marks i).card := sum_congr rfl fun i _ =>
      (List.toFinset_card_of_nodup (rowReversalPaths_simple G copies i)).symm
    _ = ∑ v, (occurrences marks v).card := (sum_occurrences marks).symm
    _ = 2*Nat.card (RowReversalVertex G copies) := by
      simp [two,Nat.card_eq_fintype_card,Nat.mul_comm]

/-- If the endpoints of a reversed block keep the same class, removing all
reversals between them costs at least the block size minus one. -/
theorem rowReversalPaths_same_class_loss {G : SimpleGraph I} {copies : ℕ} {a b : I}
    (ordered : a<b) (edge : G.Adj a b) (kept : I → List (RowReversalVertex G copies))
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G copies i))
    (classes : I → Bool) (sameClass : classes a=classes b)
    (separate : ∀ {i j x y}, i≠j → SourceAudit.BeforeIn kept i x y → SourceAudit.BeforeIn kept j y x →
      classes i≠classes j) :
    (kept a).length+(kept b).length+copies≤
      (rowReversalPaths G copies a).length+(rowReversalPaths G copies b).length+1 := by
  classical
  let pair : RowReversalGroup G := ⟨toLex (a,b),ordered,edge⟩
  let point : Fin copies ↪ RowReversalVertex G copies :=
    ⟨fun i => toLex (pair,i),fun _ _ equal => congrArg (fun v => (ofLex v).2) equal⟩
  let block : Finset (RowReversalVertex G copies) := univ.map point
  let common := block ∩ (kept a).toFinset ∩ (kept b).toFinset
  let deletedA := (rowReversalPaths G copies a).toFinset \ (kept a).toFinset
  let deletedB := (rowReversalPaths G copies b).toFinset \ (kept b).toFinset
  have sameGroup {v} (on : v∈block) : rowReversalGroupOf v=(a,b) := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp on
    rfl
  have left {v} (on : v∈block) : v∈rowReversalPaths G copies a :=
    mem_rowReversalPaths.mpr (Or.inl (congrArg Prod.fst (sameGroup on)).symm)
  have right {v} (on : v∈block) : v∈rowReversalPaths G copies b :=
    mem_rowReversalPaths.mpr (Or.inr (congrArg Prod.snd (sameGroup on)).symm)
  have forbid {x y} (atX : x∈block) (atY : y∈block) (bx : x∈kept b) (by' : y∈kept b)
      (forward : SourceAudit.BeforeIn kept a x y) : False := by
    rcases listBefore_total bx by' (listBefore_ne forward) with parallel | reverse
    · have same := (sameGroup atX).trans (sameGroup atY).symm
      have aStep := listBefore_of_sublist (rowReversalPaths_simple G copies a) (sub a) forward
      have bStep := listBefore_of_sublist (rowReversalPaths_simple G copies b) (sub b) parallel
      have first := rowReversalBefore_sameGroup same aStep
      have second := rowReversalBefore_sameGroup same bStep
      rw [sameGroup atX,ite_eq_left rfl] at first
      rw [sameGroup atX,ite_eq_right ordered.ne'] at second
      exact first.not_gt second
    · exact separate ordered.ne forward reverse sameClass
  have overlap : common.card≤1 := card_le_one_iff.mpr fun {x y} onX onY => by
    by_contra apart
    simp only [common,mem_inter,List.mem_toFinset] at onX onY
    rcases listBefore_total onX.1.2 onY.1.2 apart with xy | yx
    · exact forbid onX.1.1 onY.1.1 onX.2 onY.2 xy
    · exact forbid onY.1.1 onX.1.1 onY.2 onX.2 yx
  have accounted : block⊆deletedA ∪ deletedB ∪ common := by
    intro v on
    by_cases inA : v∈kept a
    · by_cases inB : v∈kept b
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨on,List.mem_toFinset.mpr inA⟩,List.mem_toFinset.mpr inB⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨List.mem_toFinset.mpr (right on),
          fun yes => inB (List.mem_toFinset.mp yes)⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨List.mem_toFinset.mpr (left on),
        fun yes => inA (List.mem_toFinset.mp yes)⟩))
  have blockCard : block.card=copies := by simp [block]
  have missing : copies≤deletedA.card+deletedB.card+1 := by
    exact blockCard.symm.le.trans
      ((card_le_card accounted).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) overlap)))
  have loss (i : I) :
      ((rowReversalPaths G copies i).toFinset \ (kept i).toFinset).card+(kept i).length=
        (rowReversalPaths G copies i).length := by
    rw [← List.toFinset_card_of_nodup ((sub i).nodup (rowReversalPaths_simple G copies i)),
      ← List.toFinset_card_of_nodup (rowReversalPaths_simple G copies i)]
    exact card_sdiff_add_card_eq_card fun _ present =>
      List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp present))
  have lossA := loss a
  have lossB := loss b
  change deletedA.card+(kept a).length=(rowReversalPaths G copies a).length at lossA
  change deletedB.card+(kept b).length=(rowReversalPaths G copies b).length at lossB
  omega


local notation "Before" => SourceAudit.BeforeIn

private theorem kept_reversal_order {I V : Type*} [DecidableEq V] {rows kept : I → List V}
    {i : I} (simple : (rows i).Nodup) (sub : (kept i).Sublist (rows i))
    {x y : V} (hx : x ∈ kept i) (hy : y ∈ kept i) (before : Before rows i x y) :
    Before kept i x y := by
  rcases listBefore_total hx hy (listBefore_ne before) with xy | yx
  · exact xy
  · exact (lt_asymm before.2.2 (listBefore_of_sublist simple sub yx).2.2).elim

private theorem rowReversal_same_class_overlap {I : Type*} [LinearOrder I] [Fintype I]
    {G : SimpleGraph I} {w : ℕ} {kept : I → List (RowReversalVertex G w)}
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G w i)) (classes : I → Bool)
    (separated : ∀ {i j x y}, i ≠ j → Before kept i x y → Before kept j y x → classes i ≠ classes j)
    (e : RowReversalGroup G) (same : classes (ofLex e.val).1 = classes (ofLex e.val).2) :
    ((univ : Finset (Fin w)).filter (fun j =>
       (toLex (e,j)) ∈ kept (ofLex e.val).1 ∧ (toLex (e,j)) ∈ kept (ofLex e.val).2)).card ≤ 1 := by
  let i := (ofLex e.val).1
  let j := (ofLex e.val).2
  have ij : i < j := e.property.1
  apply card_le_one.mpr
  have rule {a b : Fin w} (ab : a < b) (ia : (toLex (e,a)) ∈ kept i) (ib : (toLex (e,b)) ∈ kept i)
      (ja : (toLex (e,a)) ∈ kept j) (jb : (toLex (e,b)) ∈ kept j) : False := by
    have oldI : Before (rowReversalPaths G w) i (toLex (e,a)) (toLex (e,b)) := by
      refine rowReversalBefore_of_rank (row := i) (a := toLex (e,a)) (b := toLex (e,b))
        (Or.inl rfl) (Or.inl rfl) ?_
      apply Prod.Lex.toLex_lt_toLex.mpr
      exact Or.inr ⟨rfl, by simpa [rowReversalRank,rowReversalGroupOf,i] using ab⟩
    have oldJ : Before (rowReversalPaths G w) j (toLex (e,b)) (toLex (e,a)) := by
      refine rowReversalBefore_of_rank (row := j) (a := toLex (e,b)) (b := toLex (e,a))
        (Or.inr rfl) (Or.inr rfl) ?_
      apply Prod.Lex.toLex_lt_toLex.mpr
      exact Or.inr ⟨rfl, by
        simpa [rowReversalRank,rowReversalGroupOf,j,show (ofLex e.val).2 ≠ (ofLex e.val).1 from ij.ne']
          using ab⟩
    exact separated ij.ne (kept_reversal_order (rowReversalPaths_simple G w i) (sub i) ia ib oldI)
      (kept_reversal_order (rowReversalPaths_simple G w j) (sub j) jb ja oldJ) same
  intro a ha b hb
  obtain ⟨ia,ja⟩ := (mem_filter.mp ha).2
  obtain ⟨ib,jb⟩ := (mem_filter.mp hb).2
  rcases lt_trichotomy a b with ab | sameSlot | ba
  · exact (rule ab ia ib ja jb).elim
  · exact sameSlot
  · exact (rule ba ib ia jb ja).elim

private theorem rowReversal_retained_degree {I : Type*} [LinearOrder I] [Fintype I]
    {G : SimpleGraph I} {w : ℕ} {kept : I → List (RowReversalVertex G w)}
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G w i)) (e : RowReversalGroup G) (b : Fin w) :
    (occurrences (fun r => (kept r).toFinset) (toLex (e,b))).card =
      (if (toLex (e,b)) ∈ kept (ofLex e.val).1 then 1 else 0) +
      (if (toLex (e,b)) ∈ kept (ofLex e.val).2 then 1 else 0) := by
  classical
  let i := (ofLex e.val).1
  let j := (ofLex e.val).2
  have different : i ≠ j := e.property.1.ne
  let degree := occurrences (fun r => (kept r).toFinset) (toLex (e,b))
  have support : degree = ({i,j} : Finset I).filter (fun r => (toLex (e,b)) ∈ kept r) := by
    ext r
    rw [mem_filter,mem_insert,mem_singleton,mem_occurrences,List.mem_toFinset]
    exact ⟨fun on => ⟨mem_rowReversalPaths.mp ((sub r).subset on),on⟩, And.right⟩
  change degree.card = _
  rw [support,show ({i,j} : Finset I) = {i} ∪ {j} from by simp]
  rw [filter_union,card_union_of_disjoint]
  · by_cases hi : (toLex (e,b)) ∈ kept i <;> by_cases hj : (toLex (e,b)) ∈ kept j <;> simp [filter_singleton,hi,hj,i,j]
  · exact (disjoint_singleton.mpr (by simpa using different)).mono
      (filter_subset _ _) (filter_subset _ _)

private theorem rowReversal_repair_block_bound {I : Type*} [LinearOrder I] [Fintype I]
    {G : SimpleGraph I} {w : ℕ} (wide : 1 ≤ w) {kept : I → List (RowReversalVertex G w)}
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G w i)) (classes : I → Bool)
    (separated : ∀ {i j x y}, i ≠ j → Before kept i x y → Before kept j y x → classes i ≠ classes j)
    (e : RowReversalGroup G) :
    (∑ b : Fin w, (occurrences (fun r => (kept r).toFinset) (toLex (e,b))).card) +
      (if classes (ofLex e.val).1 = classes (ofLex e.val).2 then w-1 else 0) ≤ 2*w := by
  classical
  by_cases monochrome : classes (ofLex e.val).1 = classes (ofLex e.val).2
  · let used := (univ : Finset (Fin w)).filter (fun b =>
      (toLex (e,b)) ∈ kept (ofLex e.val).1 ∧ (toLex (e,b)) ∈ kept (ofLex e.val).2)
    have small : used.card ≤ 1 := rowReversal_same_class_overlap sub classes
      (fun {_ _ _ _} => separated) e monochrome
    have counted : (∑ b ∈ used, (1:ℕ)) = used.card := by simp
    have cap : (∑ b : Fin w, (occurrences (fun r => (kept r).toFinset) (toLex (e,b))).card) ≤ w+used.card :=
      calc
        _ ≤ ∑ b : Fin w, (1+(if b ∈ used then 1 else 0)) := by
          apply sum_le_sum
          intro b _
          rw [rowReversal_retained_degree sub]
          by_cases hi : (toLex (e,b)) ∈ kept (ofLex e.val).1 <;>
            by_cases hj : (toLex (e,b)) ∈ kept (ofLex e.val).2 <;> simp [used,hi,hj]
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter (p := (· ∈ used))]
          simp
    simp only [monochrome,ite_true]
    omega
  · simp only [monochrome,ite_false,add_zero]
    calc
      _ ≤ ∑ _b : Fin w, (2:ℕ) := sum_le_sum fun b _ => by
        rw [rowReversal_retained_degree sub]
        split <;> split <;> decide
      _ = _ := by simp [Nat.mul_comm]

open scoped Classical in
private theorem rowReversal_mass_by_edges {I : Type*} [LinearOrder I] [Fintype I]
    {G : SimpleGraph I} [Fintype (RowReversalGroup G)] {w : ℕ}
    (kept : I → List (RowReversalVertex G w)) (simple : ∀ i, (kept i).Nodup) :
    (∑ i, (kept i).length) =
      ∑ e : RowReversalGroup G, ∑ b : Fin w, (occurrences (fun r => (kept r).toFinset) (toLex (e,b))).card := by
  have size (i : I) : (kept i).toFinset.card = (kept i).length :=
    List.toFinset_card_of_nodup (simple i)
  have count := sum_occurrences (fun i => (kept i).toFinset)
  simp only [size] at count
  rw [← count]
  let f (v : RowReversalVertex G w) := (occurrences (fun r => (kept r).toFinset) v).card
  calc
    _ = ∑ v : RowReversalGroup G × Fin w, f (toLex v) :=
      Fintype.sum_equiv ofLex _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

open scoped Classical in
private theorem rowReversal_mass_count {I : Type*} [LinearOrder I] [Fintype I]
    (G : SimpleGraph I) [Fintype (RowReversalGroup G)] (w : ℕ) :
    (∑ i, (rowReversalPaths G w i).length) = Fintype.card (RowReversalGroup G)*(2*w) := by
  rw [rowReversal_mass_by_edges _ (rowReversalPaths_simple G w)]
  have full (e : RowReversalGroup G) (b : Fin w) :
      (occurrences (fun r => (rowReversalPaths G w r).toFinset) (toLex (e,b))).card = 2 := by
    rw [rowReversal_retained_degree (fun i => List.Sublist.refl (rowReversalPaths G w i))]
    simp [mem_rowReversalPaths,rowReversalIncludes,rowReversalGroupOf]
  simp [full,Nat.mul_comm]

open scoped Classical in
/-- Add the losses on distinct monochromatic reversal blocks. Every
block has its own vertices, so its necessary deletions count separately. -/
theorem rowReversalPaths_two_class_sum_loss {I : Type*} [LinearOrder I] [Fintype I]
    {G : SimpleGraph I} [Fintype (RowReversalGroup G)] {w : ℕ} (wide : 1 ≤ w)
    {kept : I → List (RowReversalVertex G w)}
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G w i)) (classes : I → Bool)
    (separated : ∀ {i j x y}, i ≠ j → Before kept i x y → Before kept j y x → classes i ≠ classes j) :
    (∑ i, (kept i).length) +
        (∑ e : RowReversalGroup G, if classes (ofLex e.val).1 = classes (ofLex e.val).2 then w-1 else 0)
      ≤ ∑ i, (rowReversalPaths G w i).length := by
  rw [rowReversal_mass_count G, rowReversal_mass_by_edges kept (fun i =>
    (sub i).nodup (rowReversalPaths_simple G w i)), ← sum_add_distrib]
  calc
    _ ≤ ∑ _e : RowReversalGroup G, 2*w := sum_le_sum fun e _ =>
      rowReversal_repair_block_bound wide sub classes (fun {_ _ _ _} => separated) e
    _ = _ := by simp

open scoped Classical in
/-- One block belongs to each neighbor of the row. -/
theorem rowReversalPaths_length_degree (G : SimpleGraph I) (copies : ℕ) (row : I) :
    (rowReversalPaths G copies row).length = (univ.filter (G.Adj row)).card * copies := by
  classical
  let items := rowReversalItems G copies row
  let targets := (univ.filter (G.Adj row)) ×ˢ (univ : Finset (Fin copies))
  let group (v : RowReversalVertex G copies) := rowReversalGroupOf v
  let neighbor (v : RowReversalVertex G copies) :=
    if row = (group v).1 then (group v).2 else (group v).1
  let forward (v : RowReversalVertex G copies) : I × Fin copies :=
    (neighbor v, (ofLex v).2)
  have order (v : RowReversalVertex G copies) : (group v).1 < (group v).2 :=
    (ofLex v).1.property.1
  have groupNeighbors (v : RowReversalVertex G copies) (member : v ∈ items) :
      G.Adj row (neighbor v) ∧ group v = (min row (neighbor v), max row (neighbor v)) := by
    rcases mem_rowReversalItems.mp member with first | second
    · change row = (group v).1 at first
      have less := first ▸ order v
      have other : neighbor v = (group v).2 := by simp [neighbor, first]
      rw [other, min_eq_left less.le, max_eq_right less.le]
      have edge : G.Adj (group v).1 (group v).2 := (ofLex v).1.property.2
      exact ⟨first.symm ▸ edge, Prod.ext first.symm rfl⟩
    · change row = (group v).2 at second
      have less := second ▸ order v
      have other : neighbor v = (group v).1 := by simp [neighbor, second, (order v).ne']
      rw [other, min_eq_right less.le, max_eq_left less.le]
      have edge : G.Adj (group v).1 (group v).2 := (ofLex v).1.property.2
      exact ⟨second.symm ▸ edge.symm, Prod.ext rfl second.symm⟩
  have equalCount : items.card = targets.card := by
    apply card_nbij forward
    · intro v member
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (groupNeighbors v member).1⟩, mem_univ _⟩
    · intro a ha b hb eq
      have same : neighbor a = neighbor b := congrArg Prod.fst eq
      have groups : group a = group b := by
        rw [(groupNeighbors a ha).2, (groupNeighbors b hb).2, same]
      have fstEq : (ofLex a).1 = (ofLex b).1 := Subtype.ext (congrArg toLex groups)
      have sndEq : (ofLex a).2 = (ofLex b).2 := congrArg (fun pair : I × Fin copies => pair.2) eq
      exact ofLex.injective (Prod.ext fstEq sndEq)
    · intro t member
      have adjacent : G.Adj row t.1 := (mem_filter.mp (mem_product.mp member).1).2
      have different : t.1 ≠ row := adjacent.ne.symm
      rcases lt_or_gt_of_ne different with below | above
      · let edge : RowReversalGroup G :=
          ⟨toLex (t.1, row), below, adjacent.symm⟩
        let v : RowReversalVertex G copies := toLex (edge, t.2)
        refine ⟨v, mem_rowReversalItems.mpr (Or.inr rfl), ?_⟩
        exact Prod.ext (ite_eq_right different.symm) rfl
      · let edge : RowReversalGroup G :=
          ⟨toLex (row, t.1), above, adjacent⟩
        let v : RowReversalVertex G copies := toLex (edge, t.2)
        refine ⟨v, mem_rowReversalItems.mpr (Or.inl rfl), ?_⟩
        exact Prod.ext (ite_eq_left rfl) rfl
  unfold rowReversalPaths
  rw [List.length_map, length_sort]
  change items.card = _
  rw [equalCount]
  change ((univ.filter (G.Adj row)) ×ˢ (univ : Finset (Fin copies))).card = _
  simp [card_product]

open scoped Classical in
/-- Every row in the complete reversal family has the same length. -/
theorem rowReversalPaths_length_complete (copies : ℕ) (row : I) :
    (rowReversalPaths (⊤ : SimpleGraph I) copies row).length = (Fintype.card I - 1) * copies := by
  rw [rowReversalPaths_length_degree]
  have neighbors (decidable : DecidablePred ((⊤ : SimpleGraph I).Adj row)) :
      @Finset.filter _ _ decidable univ = univ.erase row := by
    ext v
    simp [SimpleGraph.top_adj, ne_comm]
  rw [neighbors, card_erase_of_mem (mem_univ _), card_univ]

/-- A repair that keeps complete rows and leaves unique intersections
can keep at most one row of the complete reversal family. -/
theorem rowReversalPaths_complete_whole_row_bound (p : ℕ) (keep : Finset (Fin p))
    (unique : ∀ ⦃i j x y⦄, i ∈ keep → j ∈ keep → i ≠ j →
      x ∈ rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2 i →
      x ∈ rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2 j →
      y ∈ rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2 i →
      y ∈ rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2 j → x = y) :
    keep.card ≤ 1 ∧
      p * (∑ i ∈ keep, (rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2 i).length) ≤
        ∑ i, (rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2 i).length := by
  have small : keep.card ≤ 1 := Finset.card_le_one_iff.mpr (by
    intro i j hi hj
    by_contra different
    have edge : (⊤ : SimpleGraph (Fin p)).Adj i j := different
    obtain ⟨x, y, xy, yx⟩ := (rowReversalPaths_reverse_iff (⊤ : SimpleGraph (Fin p))
      (by decide : 2 ≤ 2) i j).mpr edge
    exact listBefore_ne xy (unique hi hj different xy.1 yx.2.1 xy.2.1 yx.1))
  refine ⟨small, ?_⟩
  simp only [rowReversalPaths_length_complete, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  calc
    p * (keep.card * ((p - 1) * 2)) ≤ p * (1 * ((p - 1) * 2)) :=
      Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ small)
    _ = p * ((p - 1) * 2) := by rw [Nat.one_mul]

/-- Keep both copies of a reversed block on its lower row and one
copy on its upper row. -/
noncomputable def rowReversalRepairPaths (G : SimpleGraph I) (i : I) : List (RowReversalVertex G 2) :=
  (rowReversalPaths G 2 i).filter (fun v =>
    decide (i = (rowReversalGroupOf v).1 ∨ (ofLex v).2 = 0))

theorem rowReversalRepairPaths_sublist (G : SimpleGraph I) (i : I) :
    (rowReversalRepairPaths G i).Sublist (rowReversalPaths G 2 i) := List.filter_sublist

theorem rowReversalRepairPaths_unique_intersections {G : SimpleGraph I}
    {i j : I} {x y : RowReversalVertex G 2} (different : i ≠ j)
    (xi : x ∈ rowReversalRepairPaths G i) (xj : x ∈ rowReversalRepairPaths G j)
    (yi : y ∈ rowReversalRepairPaths G i) (yj : y ∈ rowReversalRepairPaths G j) : x = y := by
  have block {a b : I} (earlier : a < b) {v : RowReversalVertex G 2}
      (onA : v ∈ rowReversalRepairPaths G a) (onB : v ∈ rowReversalRepairPaths G b) :
      rowReversalGroupOf v = (a, b) ∧ (ofLex v).2 = 0 := by
    have ownersA := mem_rowReversalPaths.mp ((rowReversalRepairPaths_sublist G a).subset onA)
    have ownersB := mem_rowReversalPaths.mp ((rowReversalRepairPaths_sublist G b).subset onB)
    have sorted : (rowReversalGroupOf v).1 < (rowReversalGroupOf v).2 := (ofLex v).1.property.1
    have pair : rowReversalGroupOf v = (a, b) := by
      rcases ownersA with first | first <;> rcases ownersB with second | second
      · exact (earlier.ne (first.trans second.symm)).elim
      · exact Prod.ext first.symm second.symm
      · rw [first, second] at earlier
        exact (earlier.not_gt sorted).elim
      · exact (earlier.ne (first.trans second.symm)).elim
    have picked : b = (rowReversalGroupOf v).1 ∨ (ofLex v).2 = 0 :=
      of_decide_eq_true (List.mem_filter.mp onB).2
    exact ⟨pair, picked.resolve_left (fun same => earlier.ne' (same.trans (congrArg Prod.fst pair)))⟩
  have h : rowReversalGroupOf x = rowReversalGroupOf y ∧ (ofLex x).2 = (ofLex y).2 := by
    rcases lt_or_gt_of_ne different with earlier | earlier
    · exact ⟨(block earlier xi xj).1.trans (block earlier yi yj).1.symm,
        (block earlier xi xj).2.trans (block earlier yi yj).2.symm⟩
    · exact ⟨(block earlier xj xi).1.trans (block earlier yj yi).1.symm,
        (block earlier xj xi).2.trans (block earlier yj yi).2.symm⟩
  exact ofLex.injective (Prod.ext (Subtype.ext (congrArg toLex h.1)) h.2)

/-- Three cyclic comparisons on distinct rows cannot occur in reversal
paths. The block order would put all three comparisons in one two-row block. -/
theorem rowReversalPaths_no_directed_three_cycle {G : SimpleGraph I} {copies : ℕ}
    {i j k : I} {x y z : RowReversalVertex G copies} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (xy : Before (rowReversalPaths G copies) i x y)
    (yz : Before (rowReversalPaths G copies) j y z)
    (zx : Before (rowReversalPaths G copies) k z x) : False := by
  have monotone {r u v} (step : Before (rowReversalPaths G copies) r u v) :
      (ofLex u).1 ≤ (ofLex v).1 := by
    have rank := rowReversalBefore_rank step
    unfold rowReversalRank at rank
    rcases Prod.Lex.toLex_lt_toLex.mp rank with before | ⟨same, _⟩
    · exact before.le
    · exact same.le
  have groupY : (ofLex y).1 = (ofLex x).1 :=
    le_antisymm ((monotone yz).trans (monotone zx)) (monotone xy)
  have groupZ : (ofLex z).1 = (ofLex x).1 :=
    le_antisymm (monotone zx) ((monotone xy).trans (monotone yz))
  have groupY' : rowReversalGroupOf y = rowReversalGroupOf x :=
    congrArg (fun g : RowReversalGroup G => ofLex g.val) groupY
  have groupZ' : rowReversalGroupOf z = rowReversalGroupOf x :=
    congrArg (fun g : RowReversalGroup G => ofLex g.val) groupZ
  have ownsI := mem_rowReversalPaths.mp xy.1
  have ownsJ := mem_rowReversalPaths.mp yz.1
  have ownsK := mem_rowReversalPaths.mp zx.1
  unfold rowReversalIncludes at ownsI ownsJ ownsK
  rw [groupY'] at ownsJ
  rw [groupZ'] at ownsK
  rcases ownsI with hi | hi <;> rcases ownsJ with hj | hj <;> rcases ownsK with hk | hk <;>
    first
    | exact ij (hi.trans hj.symm)
    | exact ik (hi.trans hk.symm)
    | exact jk (hj.trans hk.symm)

open scoped Classical in
/-- The two-copy repair retains exactly three incidences per block,
out of the original four. -/
theorem rowReversalRepairPaths_mass (G : SimpleGraph I) [Fintype (RowReversalGroup G)] :
    4 * (∑ i, (rowReversalRepairPaths G i).length) = 3 * ∑ i, (rowReversalPaths G 2 i).length := by
  rw [rowReversal_mass_by_edges _ (fun i =>
    (rowReversalRepairPaths_sublist G i).nodup (rowReversalPaths_simple G 2 i)),
    rowReversal_mass_count]
  have edgeMass (e : RowReversalGroup G) :
      (∑ b : Fin 2, (occurrences (fun i => (rowReversalRepairPaths G i).toFinset) (toLex (e, b))).card) = 3 := by
    rw [Fin.sum_univ_two, rowReversal_retained_degree (rowReversalRepairPaths_sublist G),
      rowReversal_retained_degree (rowReversalRepairPaths_sublist G)]
    simp [rowReversalRepairPaths, mem_rowReversalPaths, rowReversalIncludes, rowReversalGroupOf,
      e.property.1.ne', e.property.1.ne]
  simp [edgeMass]
  omega

open scoped Classical in
/-- Three incidences per block is optimal among repairs by sublists with
unique intersections. -/
theorem rowReversalRepairPaths_mass_optimal (G : SimpleGraph I) [Fintype (RowReversalGroup G)]
    (kept : I → List (RowReversalVertex G 2))
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G 2 i))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) :
    (∑ i, (kept i).length) ≤ ∑ i, (rowReversalRepairPaths G i).length := by
  have loss := rowReversalPaths_two_class_sum_loss (by decide : 1 ≤ 2) sub (fun _ => false)
    (fun {_ _ _ _} different xy yx =>
      (listBefore_ne xy (unique different xy.1 yx.2.1 xy.2.1 yx.1)).elim)
  simp at loss
  rw [rowReversal_mass_count] at loss
  have mass := rowReversalRepairPaths_mass G
  rw [rowReversal_mass_count] at mass
  omega

/-- The lower row keeps labels at or below the pivot and the upper
row keeps labels at or above it. -/
noncomputable def rowReversalCutPaths (G : SimpleGraph I) {w : ℕ} (pivot : Fin w) (i : I) :
    List (RowReversalVertex G w) :=
  (rowReversalPaths G w i).filter (fun v =>
    decide (if i = (rowReversalGroupOf v).1 then (ofLex v).2 ≤ pivot else pivot ≤ (ofLex v).2))

theorem rowReversalCutPaths_sublist (G : SimpleGraph I) {w : ℕ} (pivot : Fin w) (i : I) :
    (rowReversalCutPaths G pivot i).Sublist (rowReversalPaths G w i) := List.filter_sublist

theorem rowReversalCutPaths_unique_intersections {G : SimpleGraph I} {w : ℕ} (pivot : Fin w)
    {i j : I} {x y : RowReversalVertex G w} (different : i ≠ j)
    (xi : x ∈ rowReversalCutPaths G pivot i) (xj : x ∈ rowReversalCutPaths G pivot j)
    (yi : y ∈ rowReversalCutPaths G pivot i) (yj : y ∈ rowReversalCutPaths G pivot j) : x = y := by
  have block {a b : I} (earlier : a < b) {v : RowReversalVertex G w}
      (onA : v ∈ rowReversalCutPaths G pivot a) (onB : v ∈ rowReversalCutPaths G pivot b) :
      rowReversalGroupOf v = (a, b) ∧ (ofLex v).2 = pivot := by
    have ownersA := mem_rowReversalPaths.mp ((rowReversalCutPaths_sublist G pivot a).subset onA)
    have ownersB := mem_rowReversalPaths.mp ((rowReversalCutPaths_sublist G pivot b).subset onB)
    have sorted : (rowReversalGroupOf v).1 < (rowReversalGroupOf v).2 := (ofLex v).1.property.1
    have pair : rowReversalGroupOf v = (a, b) := by
      rcases ownersA with first | first <;> rcases ownersB with second | second
      · exact (earlier.ne (first.trans second.symm)).elim
      · exact Prod.ext first.symm second.symm
      · rw [first, second] at earlier
        exact (earlier.not_gt sorted).elim
      · exact (earlier.ne (first.trans second.symm)).elim
    have pickedA : if a = (rowReversalGroupOf v).1 then (ofLex v).2 ≤ pivot else pivot ≤ (ofLex v).2 :=
      of_decide_eq_true (List.mem_filter.mp onA).2
    have pickedB : if b = (rowReversalGroupOf v).1 then (ofLex v).2 ≤ pivot else pivot ≤ (ofLex v).2 :=
      of_decide_eq_true (List.mem_filter.mp onB).2
    have first : (ofLex v).2 ≤ pivot := by simpa only [pair, ite_true] using pickedA
    exact ⟨pair, le_antisymm first (by simpa [pair, earlier.ne'] using pickedB)⟩
  have h : rowReversalGroupOf x = rowReversalGroupOf y ∧ (ofLex x).2 = (ofLex y).2 := by
    rcases lt_or_gt_of_ne different with earlier | earlier
    · exact ⟨(block earlier xi xj).1.trans (block earlier yi yj).1.symm,
        (block earlier xi xj).2.trans (block earlier yi yj).2.symm⟩
    · exact ⟨(block earlier xj xi).1.trans (block earlier yj yi).1.symm,
        (block earlier xj xi).2.trans (block earlier yj yi).2.symm⟩
  exact ofLex.injective (Prod.ext (Subtype.ext (congrArg toLex h.1)) h.2)

open scoped Classical in
/-- The pivot is retained twice and each other copy is retained once. -/
theorem rowReversalCutPaths_occurrence_count (G : SimpleGraph I) {w : ℕ} (pivot : Fin w)
    (e : RowReversalGroup G) (b : Fin w) :
    (occurrences (fun i => (rowReversalCutPaths G pivot i).toFinset) (toLex (e, b))).card =
      1 + if b = pivot then 1 else 0 := by
  rw [rowReversal_retained_degree (rowReversalCutPaths_sublist G pivot)]
  simp [rowReversalCutPaths, mem_rowReversalPaths, rowReversalIncludes, rowReversalGroupOf,
    e.property.1.ne', e.property.1.ne]
  rcases lt_trichotomy b pivot with before | rfl | after
  · simp [before.le, before.not_ge, before.ne]
  · simp
  · simp [after.le, after.not_ge, after.ne']

open scoped Classical in
/-- Each block contributes its width plus the one shared pivot incidence. -/
theorem rowReversalCutPaths_mass (G : SimpleGraph I) [Fintype (RowReversalGroup G)] {w : ℕ}
    (pivot : Fin w) :
    (∑ i, (rowReversalCutPaths G pivot i).length) = Fintype.card (RowReversalGroup G) * (w + 1) := by
  rw [rowReversal_mass_by_edges _ (fun i =>
    (rowReversalCutPaths_sublist G pivot i).nodup (rowReversalPaths_simple G w i))]
  simp [rowReversalCutPaths_occurrence_count, sum_add_distrib]

open scoped Classical in
theorem rowReversalCutPaths_mass_optimal (G : SimpleGraph I) [Fintype (RowReversalGroup G)] {w : ℕ}
    (pivot : Fin w) (kept : I → List (RowReversalVertex G w))
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G w i))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) :
    (∑ i, (kept i).length) ≤ ∑ i, (rowReversalCutPaths G pivot i).length := by
  have positive : 1 ≤ w := by have := pivot.isLt; omega
  have loss := rowReversalPaths_two_class_sum_loss positive sub (fun _ => false)
    (fun {_ _ _ _} different xy yx =>
      (listBefore_ne xy (unique different xy.1 yx.2.1 xy.2.1 yx.1)).elim)
  simp at loss
  rw [rowReversal_mass_count] at loss
  rw [rowReversalCutPaths_mass, Nat.mul_add, Nat.mul_one]
  have split : Fintype.card (RowReversalGroup G) * (w - 1) +
      (Fintype.card (RowReversalGroup G) * w + Fintype.card (RowReversalGroup G)) =
        Fintype.card (RowReversalGroup G) * (2 * w) := by
    calc
      _ = Fintype.card (RowReversalGroup G) * ((w - 1) + (w + 1)) := by ring
      _ = _ := by rw [show (w - 1) + (w + 1) = 2 * w by omega]
  omega

/-- A center pivot keeps at least half of each row's incidences
even when an owner has mostly lower or mostly upper blocks. -/
theorem rowReversalCutPaths_middle_row_retention (G : SimpleGraph I) {w : ℕ} (positive : 0 < w)
    (i : I) :
    (rowReversalPaths G w i).length ≤
      2 * (rowReversalCutPaths G (⟨w / 2, by omega⟩ : Fin w) i).length := by
  classical
  let pivot : Fin w := ⟨w / 2, by omega⟩
  let full := (rowReversalPaths G w i).toFinset
  let kept := (rowReversalCutPaths G pivot i).toFinset
  let flip (v : RowReversalVertex G w) : RowReversalVertex G w := toLex ((ofLex v).1, (ofLex v).2.rev)
  have group (v : RowReversalVertex G w) : rowReversalGroupOf (flip v) = rowReversalGroupOf v := rfl
  have flipFlip (v : RowReversalVertex G w) : flip (flip v) = v := by
    apply (ofLex : RowReversalVertex G w ≃ RowReversalGroup G × Fin w).injective
    exact Prod.ext rfl (Fin.rev_rev _)
  have retained (v : RowReversalVertex G w) (present : v ∈ full) : v ∈ kept ∨ flip v ∈ kept := by
    rw [List.mem_toFinset] at present
    have onFlip : flip v ∈ rowReversalPaths G w i := by
      simpa only [mem_rowReversalPaths, rowReversalIncludes, group] using present
    have choice : ∀ b : Fin w, (b ≤ pivot ∨ b.rev ≤ pivot) ∧ (pivot ≤ b ∨ pivot ≤ b.rev) := by
      intro b
      have bound := b.isLt
      simp only [Fin.le_iff_val_le_val, Fin.val_rev, pivot]
      omega
    simp only [kept, List.mem_toFinset, rowReversalCutPaths, List.mem_filter,
      decide_eq_true_eq, group, present, onFlip, true_and]
    change (if i = (rowReversalGroupOf v).1 then (ofLex v).2 ≤ pivot else pivot ≤ (ofLex v).2) ∨
      (if i = (rowReversalGroupOf v).1 then (ofLex v).2.rev ≤ pivot else pivot ≤ (ofLex v).2.rev)
    split <;> simp only [*]
  have included : full ⊆ kept ∪ kept.image flip := by
    intro v fullV
    rcases retained v fullV with original | flipped
    · exact mem_union.mpr (Or.inl original)
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_, flipped, flipFlip v⟩))
  have keptSimple := (rowReversalCutPaths_sublist G pivot i).nodup (rowReversalPaths_simple G w i)
  have fullSize : full.card = (rowReversalPaths G w i).length :=
    List.toFinset_card_of_nodup (rowReversalPaths_simple G w i)
  have keptSize : kept.card = (rowReversalCutPaths G pivot i).length := List.toFinset_card_of_nodup keptSimple
  rw [← fullSize, ← keptSize]
  calc
    full.card ≤ (kept ∪ kept.image flip).card := card_le_card included
    _ ≤ kept.card + (kept.image flip).card := card_union_le _ _
    _ ≤ 2 * kept.card := by have h := card_image_le (s := kept) (f := flip); omega

end OnlineReachabilityPreservers
