import OnlineReachabilityPreservers.OfflineSccCompose
import OnlineReachabilityPreservers.SteinerUnarySccDemandReadyMachine
import OnlineReachabilityPreservers.SteinerUnarySccLiftConnectorsMachine

/-! Theorem 4 on arbitrary directed graphs, with a native clock on the entire algorithm. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (result graphWord queue graph_eq rows_eq)
variable {n : ℕ}

abbrev prepare : Prepare where
  L := steinerUnarySccDemandReadyMachine.Λ
  S := steinerUnarySccDemandReadyMachine.σ
  labels := steinerUnarySccDemandReadyMachine.ΛFin
  regs := steinerUnarySccDemandReadyMachine.σFin
  entry := steinerUnarySccDemandReadyMachine.main
  init := steinerUnarySccDemandReadyMachine.initialState
  code := steinerUnarySccDemandReadyMachine.m

abbrev expand : Lift where
  L := steinerUnarySccLiftConnectorsMachine.Λ
  S := steinerUnarySccLiftConnectorsMachine.σ
  labels := steinerUnarySccLiftConnectorsMachine.ΛFin
  regs := steinerUnarySccLiftConnectorsMachine.σFin
  entry := steinerUnarySccLiftConnectorsMachine.main
  init := steinerUnarySccLiftConnectorsMachine.initialState
  code := steinerUnarySccLiftConnectorsMachine.m

abbrev Q := @steinerUnarySccCondensationRows
abbrev P := @steinerUnarySccProjectedDemandRows

theorem rawEq (G : List (Arc n)) : encodeSteinerUnarySccCondensation G [] = rawGraph G :=
  congrArg (fun s => s ++ [sep]) (graph_eq G)

theorem loadEq (raw requests : Word) :
    steinerUnarySccDemandReadyStart raw requests =
      ⟨some prepare.entry,prepare.init,inputs raw requests⟩ := by
  apply congrArg (TM2.Cfg.mk (some prepare.entry) prepare.init)
  funext i
  fin_cases i <;> rfl

theorem expandEq (raw keys : Word) :
    steinerUnarySccLiftConnectorsStart raw keys =
      ⟨some expand.entry,expand.init,keysInput raw keys⟩ := by
  apply congrArg (TM2.Cfg.mk (some expand.entry) expand.init)
  funext i
  fin_cases i <;> rfl

noncomputable section

def selected (G D : List (Arc n)) := result (Q G) (P G D)
def lifts (G H : List (Arc n)) := steinerUnarySccLiftChoices (steinerUnarySccCondensationCrossings G) H
def output (G D : List (Arc n)) :=
  if D.isEmpty then [] else steinerSccConnectorRows G.toFinset ++ lifts G (selected G D)

theorem lengths (G D : List (Arc n)) :
    (Q G).length ≤ G.length ∧ (P G D).length = D.length := by
  obtain ⟨unique,eq⟩ := steinerUnarySccCondensationRows_exact G
  exact ⟨(OfflineController.original_spec G D _ unique eq).2,
    (congrArg List.length (steinerUnarySccProjectedDemandRows_eq G D)).trans (List.length_map _)⟩

theorem liftLength (G H : List (Arc n)) : (lifts G H).length ≤ H.length := by
  unfold lifts steinerUnarySccLiftChoices
  induction H with
  | nil => simp
  | cons e H ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    cases steinerUnarySccLiftRepresentative e (steinerUnarySccCondensationCrossings G) <;>
      simp only [Option.toList_none,Option.toList_some,List.length_cons,List.length_nil] <;> omega

theorem exact_output (G D : List (Arc n)) : (output G D).toFinset = offlinePreserver G.toFinset D := by
  obtain ⟨unique,eq⟩ := steinerUnarySccCondensationRows_exact G
  have crossing : ∀ key ∈ selected G D, key.1 ≠ key.2 := by
    intro key mem
    have edge := (subgraph (Q G) (P G D)).1 (List.mem_toFinset.mpr mem)
    change key ∈ (steinerUnarySccCondensationRows G).toFinset at edge
    rw [eq] at edge
    exact (edge_condensation.mp edge).1
  have selectedEq : selected G D = result (Q G) (D.map (projectDemand G.toFinset)) := by
    unfold selected P
    rw [steinerUnarySccProjectedDemandRows_eq]
    rfl
  have prior := (OfflineController.original_spec G D _ unique eq).1
  unfold output
  rw [apply_ite List.toFinset, List.toFinset_nil]
  have same : (steinerSccConnectorRows G.toFinset ++ lifts G (selected G D)).toFinset =
      connectors G.toFinset ∪ liftedArcs G.toFinset (selected G D).toFinset :=
    steinerUnarySccLiftConnectors_edges G (selected G D) crossing
  rw [same,selectedEq]
  exact prior

def clock := cleanedClock prepare expand
  (outerClock steinerUnarySccDemandReadyClock steinerUnarySccLiftConnectorsClock)

abbrev fullMachine := machine prepare expand

def prepared (G D : List (Arc n)) : Left :=
  let K := Q G
  let Y := P G D
  (steinerUnarySccDemandReadyHalted (steinerUnarySccGraphCrossingAnswer G).reverse
    (encodeSteinerUnaryCutRowStream K) (steinerUnarySccLabelTableAnswer G ++ [sep])
    (steinerUnaryOriginalLateGraph G).reverse (encodeSteinerUnaryCutRowStream Y)
    (steinerUnarySccConnectorGraphWord K) (encodeSteinerUnaryCutRowStream G)
    (steinerUnarySccProjectionStreamAnswer G D).reverse).stk

def lifted (G H : List (Arc n)) : Right :=
  let K := Q G
  let C := steinerSccConnectorRows G.toFinset
  let R := lifts G H
  (steinerUnarySccLiftConnectorsHalted
    (encodeSteinerUnarySccLiftArchive (steinerUnarySccCondensationCrossings G))
    (steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G.toFinset))
    (encodeSteinerUnaryCutRowStream K)
    (steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G.toFinset)))
    (encodeSteinerUnaryCutRowStream C) (steinerUnarySccLabelTableAnswer G) []
    (steinerUnaryOriginalLateGraph G).reverse [] (encodeSteinerUnaryCutRowStream R)).stk

def prepRun (G D : List (Arc n)) : PrepRun prepare (rawGraph G) (rows D) (prepared G D)
      (steinerUnarySccDemandReadyClock.eval ((rawGraph G).length+(rows D).length)) := by
    have run := steinerUnarySccDemandReadyMachine_run G D []
    change EvalsToInTime (TM2.step prepare.code)
      (steinerUnarySccDemandReadyStart (encodeSteinerUnarySccCondensation G []) (encodeSteinerUnaryCutRowStream D))
      (some ⟨none,prepare.init,prepared G D⟩)
      (steinerUnarySccDemandReadyClock.eval ((encodeSteinerUnarySccCondensation G []).length+
        (encodeSteinerUnaryCutRowStream D).length)) at run
    rw [loadEq,rawEq,rows_eq] at run
    exact run

def liftsRun (G H : List (Arc n)) : LiftRun expand (rawGraph G) (queue H) (lifted G H)
      (steinerUnarySccLiftConnectorsClock.eval ((rawGraph G).length+(rows H).length)) := by
    have run := steinerUnarySccLiftConnectorsMachine_run G H [] []
    change EvalsToInTime (TM2.step expand.code)
      (steinerUnarySccLiftConnectorsStart (encodeSteinerUnarySccCondensation G []) (encodeSteinerUnarySccLiftQueries H []))
      (some ⟨none,expand.init,lifted G H⟩)
      (steinerUnarySccLiftConnectorsClock.eval ((encodeSteinerUnarySccCondensation G []).length+
        (encodeSteinerUnaryCutRowStream H).length)) at run
    rw [expandEq,rawEq,encodeSteinerUnarySccLiftQueries,rows_eq] at run
    exact run

theorem prepQ (G D : List (Arc n)) : prepared G D 64 = graphWord (Q G) := graph_eq _
theorem prepP (G D : List (Arc n)) : prepared G D 63 = rows (P G D) := rows_eq _
theorem prepG (G D : List (Arc n)) : prepared G D 53 = (graphWord G).reverse :=
  congrArg List.reverse (graph_eq G)
theorem liftC (G H : List (Arc n)) : lifted G H 42 = rows (steinerSccConnectorRows G.toFinset) := rows_eq _
theorem liftR (G H : List (Arc n)) : lifted G H 64 = rows (lifts G H) := rows_eq _

/-- From one directed graph and one demand stream, including the empty case.
The program leaves only the output edge stream and halts in polynomial time. -/
def theorem4Run (G D : List (Arc n)) :=
  combined prepare expand steinerUnarySccDemandReadyClock steinerUnarySccLiftConnectorsClock
    G D (Q G) (P G D) (steinerSccConnectorRows G.toFinset) (lifts G (result (Q G) (P G D)))
    (lengths G D).1 (lengths G D).2 (steinerSccConnectorRows_exact G.toFinset).2
    (liftLength G (result (Q G) (P G D))) (prepared G D) (lifted G (result (Q G) (P G D)))
    (prepRun G D) (prepQ G D) (prepP G D) (prepG G D) (liftsRun G (result (Q G) (P G D)))
    (liftC G (result (Q G) (P G D))) (liftR G (result (Q G) (P G D)))

end

end OnlineReachabilityPreservers.OfflineScc
