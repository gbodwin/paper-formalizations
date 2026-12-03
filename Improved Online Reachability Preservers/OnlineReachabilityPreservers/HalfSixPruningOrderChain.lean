import OnlineReachabilityPreservers.OppositeIntersectionPruning

/-! A chain of twelve successive reversed blocks with an exact pruning loss. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

local notation "Before" => SourceAudit.BeforeIn

private def repairChainBlock (g : Fin 12) : List (Fin 204) :=
  List.ofFn fun j : Fin 17 => ⟨g.val*17+j.val, by
    have below := g.isLt
    have also := j.isLt
    omega⟩

def repairChainRows (i : Fin 13) : List (Fin 204) :=
  (if _ : 0 < i.val then (repairChainBlock ⟨i.val-1,by have hi := i.isLt; omega⟩).reverse else []) ++
    (if h : i.val < 12 then repairChainBlock ⟨i.val,h⟩ else [])

private def repairChainHeight (river : Fin 13) (v : Fin 204) : ℕ :=
  let block := v.val/17
  let position := v.val%17
  if block+1=river.val then 18+position else
    if block=river.val then 17-position else if block<river.val then 0 else 17

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem repairChain_other_order :
    ∀ r i : Fin 13, i≠r → (repairChainRows i).Pairwise (fun x y => repairChainHeight r x≤repairChainHeight r y) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem repairChain_river_order :
    ∀ r : Fin 13, (repairChainRows r).Pairwise (fun x y => repairChainHeight r y<repairChainHeight r x) := by
  decide +kernel

private theorem repairChain_step {i : Fin 13} {x y : Fin 204} {R : Fin 204 → Fin 204 → Prop}
    (ordered : (repairChainRows i).Pairwise R) (step : Before repairChainRows i x y) : R x y := by
  have xFit := List.idxOf_lt_length_of_mem step.1
  have yFit := List.idxOf_lt_length_of_mem step.2.1
  have relation := List.pairwise_iff_getElem.mp ordered _ _ xFit yFit step.2.2
  rwa [List.getElem_idxOf xFit,List.getElem_idxOf yFit] at relation

/-- A fixed river decreases in height while all the arcs are nondecreasing. -/
theorem repairChainRows_fullFree (cutoff : ℕ) : BridgeFree (Before repairChainRows) cutoff := by
  intro d _
  refine ⟨fun bridge => ?_⟩
  have increasing : Monotone (repairChainHeight bridge.river ∘ bridge.vertex) :=
    Fin.monotone_iff_le_succ.mpr fun i =>
      repairChain_step (repairChain_other_order bridge.river (bridge.arc i) (bridge.river_ne_arc i).symm)
        (bridge.arcStep i)
  have decreases := repairChain_step (repairChain_river_order bridge.river) bridge.riverStep
  exact decreases.not_ge (increasing (Fin.zero_le _))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem repairChainRows_counts :
    (∀ i, (repairChainRows i).Nodup) ∧ (∑ i, (repairChainRows i).length)=408 := by
  exact ⟨by decide +kernel,by decide +kernel⟩

/-- Pruning keeps the forward block and the least vertex of the reversed block. -/
def repairChainPrunedRows (i : Fin 13) : List (Fin 204) :=
  (repairChainRows i).filter fun v => decide (v.val/17=i.val ∨ v.val%17=0)

private def repairChainBeforeBool (row : List (Fin 204)) (x y : Fin 204) : Bool :=
  row.contains x && row.contains y && decide (row.idxOf x < row.idxOf y)

private theorem repairChainBeforeBool_iff (rows : Fin 13 → List (Fin 204)) (i : Fin 13) (x y : Fin 204) :
    repairChainBeforeBool (rows i) x y = true ↔ Before rows i x y := by
  simp [repairChainBeforeBool,BeforeIn,and_assoc]

private def repairChainPrunable (i : Fin 13) (v : Fin 204) : Bool :=
  (List.finRange 13).any fun j => decide (j < i) && (repairChainRows i).any fun u =>
    repairChainBeforeBool (repairChainRows i) v u && repairChainBeforeBool (repairChainPrunedRows j) u v

private theorem repairChainPrunable_iff (i : Fin 13) (v : Fin 204) :
    repairChainPrunable i v = true ↔ ∃ j : Fin 13, j < i ∧ ∃ u,
      Before repairChainRows i v u ∧ Before repairChainPrunedRows j u v := by
  simp only [repairChainPrunable,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.mem_finRange,true_and,repairChainBeforeBool_iff]
  constructor
  · rintro ⟨j,earlier,u,_,step,back⟩
    exact ⟨j,earlier,u,step,back⟩
  · rintro ⟨j,earlier,u,step,back⟩
    exact ⟨j,earlier,u,step.2.1,step,back⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem repairChainPruning_checked : ∀ i : Fin 13,
    (repairChainRows i).all (fun v => decide (v.val/17=i.val ∨ v.val%17=0) == !repairChainPrunable i v) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem repairChainRows_pruning : removeOppositeIntersections repairChainRows = repairChainPrunedRows := by
  classical
  funext i
  have equality (rank : ℕ) (row : Fin 13) (atRank : row.val=rank) :
      removeOppositeIntersections repairChainRows row=repairChainPrunedRows row := by
    induction rank using Nat.strong_induction_on generalizing row with
    | h rank ih =>
      rw [removeOppositeIntersections]
      unfold repairChainPrunedRows
      apply List.filter_congr
      intro v present
      have check := List.all_eq_true.mp (repairChainPruning_checked row) v present
      rw [beq_iff_eq] at check
      rw [check]
      apply Bool.eq_iff_iff.mpr
      have negated : (!repairChainPrunable row v) = true ↔ ¬repairChainPrunable row v = true := by
        cases repairChainPrunable row v <;> decide
      simp only [decide_eq_true_eq]
      refine (not_congr (Iff.trans ?_ (repairChainPrunable_iff row v).symm)).trans negated.symm
      constructor
      · rintro ⟨j,u,forward,reverse⟩
        exact ⟨j.val,j.property,u,forward,by
          have earlier : j.val.val<rank := atRank ▸ j.property
          change Before (removeOppositeIntersections repairChainRows) j.val u v at reverse
          unfold BeforeIn at reverse ⊢
          rwa [ih _ earlier j.val rfl] at reverse⟩
      · rintro ⟨j,earlier,u,forward,reverse⟩
        refine ⟨⟨j,earlier⟩,u,forward,?_⟩
        have before : j.val<rank := atRank ▸ earlier
        change Before (removeOppositeIntersections repairChainRows) j u v
        unfold BeforeIn at reverse ⊢
        rwa [ih _ before j rfl]
  exact equality i.val i rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem repairChainPrunedRows_counts :
    (∑ i, (repairChainPrunedRows i).length)=216 ∧ (∀ i, (repairChainPrunedRows i).length≤18) := by
  exact ⟨by decide +kernel,by decide +kernel⟩

end OnlineReachabilityPreservers.SourceAudit
