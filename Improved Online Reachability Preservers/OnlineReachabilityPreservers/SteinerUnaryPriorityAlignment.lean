import OnlineReachabilityPreservers.SteinerUnaryFirstAlignedFlagMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphReachBatchMachine
import OnlineReachabilityPreservers.SteinerUnaryPrioritySuccessor

/-! Align the native edge and reachability responses for one priority successor. -/

namespace OnlineReachabilityPreservers

open StateTransition

/-- Query each possible outgoing edge in the same order used by the candidate scan. -/
def steinerUnaryPriorityArcQueries {n : ℕ} (source : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).map fun candidate => (source,candidate)

/-- Query whether each possible successor can reach the target, in the same order. -/
def steinerUnaryPriorityReachQueries {n : ℕ} (target : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).map fun candidate => (candidate,target)

/-- Pair the outgoing-edge and reachability flags of each candidate. -/
def steinerUnaryPriorityFlags {n : ℕ} (arcs : Arcs (Fin n)) (eligible : Finset (Fin n)) (source : Fin n) :
    List (Bool × Bool) :=
  (List.finRange n).map fun v => (decide ((source,v) ∈ arcs),decide (v ∈ eligible))

/-- The first pair of true flags encodes the least eligible successor's vertex rank. -/
theorem steinerUnaryPriorityFlags_rank {n : ℕ} (arcs : Arcs (Fin n)) (eligible : Finset (Fin n)) (source : Fin n) :
    steinerUnaryFirstAlignedFlagRank (steinerUnaryPriorityFlags arcs eligible source) =
      (steinerUnaryLeastSuccessor arcs eligible source).map Fin.val := by
  let valid (v : Fin n) := decide (v ∈ eligible ∧ Edge arcs source v)
  have same : ((fun (q : Bool × Bool) => q.1 && q.2) ∘
      (fun v => (decide ((source,v) ∈ arcs),decide (v ∈ eligible)))) = valid := by
    funext v
    by_cases edge : (source,v) ∈ arcs <;> by_cases contained : v ∈ eligible <;>
      simp [valid,Function.comp_apply,Edge,edge,contained]
  rw [steinerUnaryFirstAlignedFlagRank,steinerUnaryPriorityFlags,List.findIdx?_map,same,
    steinerUnaryLeastSuccessor,List.find?_eq_bind_findIdx?_getElem?]
  change (List.finRange n).findIdx? valid =
    (((List.finRange n).findIdx? valid).bind fun i => (List.finRange n)[i]?).map Fin.val
  cases found : (List.finRange n).findIdx? valid with
  | none => rfl
  | some index =>
    obtain ⟨fits,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    rw [Option.bind_some,List.getElem?_eq_getElem fits,Option.map_some,List.getElem_finRange]
    rfl

/-- The two input tapes are exactly the tagged arc-table reply and native reachability reply. -/
theorem steinerUnaryPriorityFlags_tapes {n : ℕ} (graph arcs : List (Fin n × Fin n)) (source target : Fin n) :
    let flags := steinerUnaryPriorityFlags arcs.toFinset (reaches graph.toFinset target) source
    let start := steinerUnaryFirstAlignedFlagStart flags
    start.stk 0 =
      ((steinerUnaryPriorityArcQueries source).map fun arc => some (decide (arc ∈ arcs.toFinset))).map
        steinerGraphSeedWordSymbol ∧
    start.stk 1 = steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target) := by
  intro flags start
  constructor
  · change ((List.finRange n).map (fun v => (decide ((source,v) ∈ arcs.toFinset),
      decide (v ∈ reaches graph.toFinset target)))).map
      (fun bit => steinerGraphSeedWordSymbol (some bit.1)) = _
    simp only [steinerUnaryPriorityArcQueries,List.map_map,Function.comp_def]
  · change ((List.finRange n).map (fun v => (decide ((source,v) ∈ arcs.toFinset),
      decide (v ∈ reaches graph.toFinset target)))).map
      (fun bit => steinerGraphSeedWordSymbol (some bit.2)) = _
    simp only [steinerUnaryGraphReachBatchAnswer,steinerUnaryPriorityReachQueries,List.map_map,Function.comp_def]

/-- Given the two exact native flag words, execute the successor scan in at most 2n+4 transitions. -/
noncomputable def steinerUnaryPriorityFlagsMachine_run {n : ℕ} (graph arcs : List (Fin n × Fin n))
    (source target : Fin n) :
    let eligible := reaches graph.toFinset target
    let flags := steinerUnaryPriorityFlags arcs.toFinset eligible source
    let answer := (steinerUnaryLeastSuccessor arcs.toFinset eligible source).map Fin.val
    EvalsToInTime steinerUnaryFirstAlignedFlagMachine.step (steinerUnaryFirstAlignedFlagStart flags)
      (some (steinerUnaryFirstAlignedFlagHalted answer)) (2*n+4) := by
  intro eligible flags answer
  have run := steinerUnaryFirstAlignedFlagMachine_run flags
  have exactRank : steinerUnaryFirstAlignedFlagRank flags = answer := steinerUnaryPriorityFlags_rank _ _ _
  have length : flags.length=n := by simp only [flags,steinerUnaryPriorityFlags,List.length_map,List.length_finRange]
  simp only [steinerUnaryFirstAlignedFlagClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,exactRank,length] at run
  exact run

end OnlineReachabilityPreservers
