import OnlineReachabilityPreservers.OfflineNativeOrder
import OnlineReachabilityPreservers.SteinerUnaryGraphReachBatchMachine

/-! Theorem 4. Native greedy deletion with the concrete sorter, reachability
batch machine and deletion decision. Two loaded input tapes, one result tape. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing

variable {n : ℕ}

theorem rows_eq (G : List (Arc n)) : encodeSteinerUnaryCutRowStream G = rows G := by
  induction G with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    unfold encodeSteinerUnaryCutRowStream at ih ⊢
    simp only [rows,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
      List.map_append,List.map_replicate,ih]
    rfl

theorem graph_eq (G : List (Arc n)) :
    (encodeSteinerUnaryGraphHopCodes G).map pack = graphWord G := by
  rw [graphWord,← rows_eq]
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,encodeSteinerUnaryCutRowStream,
    prefixWord,tally,List.map_map,List.map_append,List.map_replicate,List.map_cons,List.append_assoc]
  rfl

abbrev batch : Batch where
  L := steinerUnaryGraphReachBatchMachine.Λ
  S := steinerUnaryGraphReachBatchMachine.σ
  labels := steinerUnaryGraphReachBatchMachine.ΛFin
  regs := steinerUnaryGraphReachBatchMachine.σFin
  entry := steinerUnaryGraphReachBatchMachine.main
  init := steinerUnaryGraphReachBatchMachine.initialState
  code := steinerUnaryGraphReachBatchMachine.m

noncomputable section

def sortProof (G qs : List (Arc n)) :
    Run sorter batch (.sort sorter.entry) (beginState G qs) (some .header)
      {pending := graphWord (order G), demands := queue qs}
      (steinerUnaryCanonicalGraphWordClock.eval (width n G.length qs.length)) := by
  have exec := sortCall sorter batch (queue qs) (sortedRun G)
  rw [graph_eq,graph_eq] at exec
  refine ⟨exec.toEvalsTo,exec.steps_le_m.trans (monoClock _ ?_)⟩
  have len := congrArg List.length (graph_eq G)
  rw [List.length_map] at len
  rw [len]
  exact (Nat.le_add_right _ _).trans (batch_length G qs le_rfl)

def batchProof (qs : List (Arc n)) (m : ℕ) :
    BatchBound batch qs m (steinerUnaryGraphReachBatchClock.eval (width n m qs.length)) := by
  intro xs fits
  let input := encodeSteinerUnaryGraphReachBatch qs []
  let w := steinerUnarySccConnectorGraphWord xs
  let out := steinerUnaryGraphReachBatchAnswer xs qs
  let t := steinerUnaryGraphReachBatchClock.eval (w.length+(encodeSteinerUnaryCutRowStream qs).length)
  have r := steinerUnaryGraphReachBatchMachine_run xs qs []
  have start : steinerUnaryGraphReachBatchStart input w =
      ⟨some batch.entry,batch.init,batchTapes input w []⟩ := by
    apply congrArg (TM2.Cfg.mk (some batch.entry) batch.init)
    funext i
    fin_cases i <;> rfl
  have finish : steinerUnaryGraphReachBatchHalted [] w out =
      ⟨none,batch.init,batchTapes [] w out⟩ := by
    apply congrArg (TM2.Cfg.mk none batch.init)
    funext i
    fin_cases i <;> rfl
  change EvalsToInTime (TM2.step batch.code) (steinerUnaryGraphReachBatchStart input w)
    (some (steinerUnaryGraphReachBatchHalted [] w out)) t at r
  rw [start,finish] at r
  have j : BatchRun batch input w out t := r
  have eqw : w = graphWord xs := graph_eq xs
  have eqq : input = queue qs := by rw [queue,← rows_eq]; rfl
  rw [eqq,eqw] at j
  refine ⟨j.toEvalsTo,j.steps_le_m.trans ?_⟩
  unfold t
  apply monoClock
  rw [eqw,rows_eq]
  exact batch_length xs qs fits

def greedyClock := loopClock steinerUnaryCanonicalGraphWordClock steinerUnaryGraphReachBatchClock
abbrev machine := controller sorter batch

/-- Native time includes sorting, trial construction, all searches, decisions and commits. -/
def nativeRun (G qs : List (Arc n)) :
    EvalsToInTime machine.step (cfg sorter batch (some machine.main) (beginState G qs))
      (some (cfg sorter batch none (endState G qs)))
      (greedyClock.eval (n+G.length+qs.length+2)) := by
  have all := fullRun sorter batch G qs (sortProof G qs) (batchProof qs G.length)
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (total_le _ _ (by omega) (by omega) (by omega))⟩

theorem output (G qs : List (Arc n)) :
    (cfg sorter batch none (endState G qs)).stk machine.k₁ = rows (result G qs) := rfl

/-- The running time of the quotient pass is bounded on the original instance.
Input preparation and the final lifted union are separate operations. -/
def quotientRun (G qs K : List (Arc n))
    (unique : K.Nodup) (exactSet : K.toFinset = condensation G.toFinset) :
    let P := qs.map (projectDemand G.toFinset)
    EvalsToInTime machine.step (cfg sorter batch (some machine.main) (beginState K P))
      (some (cfg sorter batch none (endState K P)))
      (greedyClock.eval (n+G.length+qs.length+2)) := by
  intro P
  have cap := (original_spec G qs K unique exactSet).2
  have r := nativeRun K P
  refine ⟨r.toEvalsTo,r.steps_le_m.trans (monoClock greedyClock ?_)⟩
  unfold P
  rw [List.length_map]
  omega

end

end OnlineReachabilityPreservers.OfflineController
