import OnlineReachabilityPreservers.AssignmentNativeCheck
import OnlineReachabilityPreservers.SteinerUnaryPriorityForwardStepMachine
import OnlineReachabilityPreservers.OfflineNativeTape

/-! Algorithm 3's strict purchase test from the original priority path search.
No path, purchase, cardinality, or comparison bit is supplied as input. -/
namespace OnlineReachabilityPreservers.AssignmentTrial
open OfflineNativeDecision (Symbol Word flag token rows Arc)
open StateTransition Turing Turing.TM2.Stmt StackIndexEmbedding
open StackMachineTag (Program)

open Polynomial
variable {n : ℕ}

abbrev worker : Forward where
  L := steinerUnaryPriorityForwardStepMachine.Λ
  S := steinerUnaryPriorityForwardStepMachine.σ
  labels := steinerUnaryPriorityForwardStepMachine.ΛFin
  regs := steinerUnaryPriorityForwardStepMachine.σFin
  entry := steinerUnaryPriorityForwardStepMachine.main
  init := steinerUnaryPriorityForwardStepMachine.initialState
  code := steinerUnaryPriorityForwardStepMachine.m

abbrev core := steinerUnaryPriorityForwardStepMachine

def start (G H : List (Arc n)) (d : Arc n) :=
  steinerUnaryPriorityForwardStepStart (steinerUnarySccConnectorGraphWord G)
    (encodeSteinerUnaryCutRowStream H) (encodeSteinerUnaryPriorityQueryKey d.1.val)
    (encodeSteinerUnaryPriorityQueryKey d.2.val)

def width (G H : List (Arc n)) (d : Arc n) :=
  (steinerUnarySccConnectorGraphWord G).length + (encodeSteinerUnaryCutRowStream H).length +
  (encodeSteinerUnaryPriorityQueryKey d.1.val).length + (encodeSteinerUnaryPriorityQueryKey d.2.val).length

def delta (G H : List (Arc n)) (d : Arc n) :=
  (pathArcs (forwardPath G.toFinset H.toFinset d.1 d.2) \ H.toFinset).card

noncomputable section

def updated (G H : List (Arc n)) (d : Arc n) :=
  steinerUnaryPriorityForwardUpdated G H d.1 d.2

def stop (G H : List (Arc n)) (d : Arc n) :=
  steinerUnaryPriorityForwardStepHalted (steinerUnarySccConnectorGraphWord G)
    (encodeSteinerUnaryCutRowStream (updated G H d)) (encodeSteinerUnaryCutRowStream G)
    (encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val))
    (steinerUnaryGraphReachBatchAnswer G (steinerUnaryPriorityReachQueries d.2))
    (encodeSteinerUnaryPriorityQueryKey d.2.val)
    (encodeSteinerUnaryPriorityPathAnswer [] (forwardPath G.toFinset H.toFinset d.1 d.2))

theorem delta_eq (G H : List (Arc n)) (d : Arc n) (unique : H.Nodup) :
    (updated G H d).length = H.length + delta G H d := by
  obtain ⟨simple,eq⟩ := steinerUnaryPriorityForwardUpdated_spec G H d.1 d.2 unique
  unfold updated delta
  rw [← List.toFinset_card_of_nodup simple,← List.toFinset_card_of_nodup unique,eq,forwardStep,
      Finset.union_comm,← Finset.card_sdiff_add_card,Nat.add_comm]
  simp [forwardEdges,pathArcs]

def pathRun (G H : List (Arc n)) (d : Arc n) :
    EvalsToInTime core.step (start G H d) (some (stop G H d))
      (steinerUnaryPriorityForwardStepClock.eval (width G H d)) :=
  steinerUnaryPriorityForwardStepMachine_run G H d.1 d.2

def trialClock : Polynomial ℕ :=
  let t := steinerUnaryPriorityForwardStepClock
  let q := X + Polynomial.C (steinerFinTM2PushBound core)*t
  let two := Polynomial.C 2
  let one := Polynomial.C 1
  (X+one+(X+one)) + t + (q+one+(q+one)) +
    (two*X+(two*q*(two*X+Polynomial.C 3)+one)) + (X*(two*q)+one)

def lastFrame (G H : List (Arc n)) (d : Arc n) (p F : ℕ) :=
  final (stop G H d).stk p F (delta G H d)

/-- One trial from the graph, previous purchases, endpoints, p and twice F,
all unary. Output includes both the candidate purchase and its actual path. -/
def nativeRun (G H : List (Arc n)) (d : Arc n) (p F : ℕ) (unique : H.Nodup) :
    Run worker (.scan false) (initial (start G H d).stk p F) none (lastFrame G H d p F)
      (trialClock.eval (width G H d + p + 2*F)) := by
  let x := width G H d + p + 2*F
  let T := steinerUnaryPriorityForwardStepClock
  let q := x + steinerFinTM2PushBound core * T.eval x
  have src : (start G H d).stk 8 = rows H := OfflineController.rows_eq H
  have dst : (stop G H d).stk 8 = rows (updated G H d) := OfflineController.rows_eq _
  have run := trial worker p F H (updated G H d) (delta G H d) (delta_eq G H d unique)
    _ _ src dst (pathRun G H d)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have hw : width G H d ≤ x := by unfold x; omega
  have hp : p ≤ x := by unfold x; omega
  have small : (rows H).length ≤ x := by
    apply le_trans _ hw
    unfold width
    rw [OfflineController.rows_eq]
    omega
  have old := (OfflineController.rows_complete H).1.trans small
  have clock : T.eval (width G H d) ≤ T.eval x := OfflineController.monoClock T hw
  have new : (rows (updated G H d)).length ≤ q := by
    have grow := steinerFinTM2FrameLength_le core (pathRun G H d) 8
    rw [src,dst] at grow
    exact grow.trans (Nat.add_le_add small (Nat.mul_le_mul_left _ clock))
  have dd : delta G H d ≤ q := by
    have card := (OfflineController.rows_complete (updated G H d)).1.trans new
    rw [delta_eq G H d unique] at card
    omega
  change cost (T.eval (width G H d)) p H.length (delta G H d) (rows H).length
      (rows (updated G H d)).length ≤ trialClock.eval x
  simp only [trialClock,eval_add,eval_mul,eval_C,eval_X,cost]
  change _ ≤ cost (T.eval x) x x q x q
  unfold cost
  gcongr

theorem output_spec (G H : List (Arc n)) (d : Arc n) (p F : ℕ) (unique : H.Nodup) :
    let f := lastFrame G H d p F
    f.work 8 = rows (updated G H d) ∧
    f.work 35 = encodeSteinerUnaryPriorityPathAnswer [] (forwardPath G.toFinset H.toFinset d.1 d.2) ∧
    f.answer = [flag (decide (F < p*delta G H d))] ∧
    f.answer = [flag (quotaTrialWithWordWork G H n p F d).1] ∧
    (updated G H d).Nodup ∧ (updated G H d).toFinset = forwardStep G.toFinset H.toFinset d := by
  intro f
  have eq := (quotaTrialWithWordWork_spec G H p F d unique).1
  rw [Fintype.card_fin] at eq
  exact ⟨OfflineController.rows_eq _,rfl,final_answer _ _ _ _,by rw [eq]; exact final_answer _ _ _ _,
    steinerUnaryPriorityForwardUpdated_spec G H d.1 d.2 unique⟩
end

end OnlineReachabilityPreservers.AssignmentTrial
