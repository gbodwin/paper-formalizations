import OnlineReachabilityPreservers.AssignmentControlSearch
import OnlineReachabilityPreservers.OfflineSccNative
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open OfflineController (pack Small prefixWord rows_append)
open OfflineScc (lifts)

def merge (G L : List (Arc n)) := steinerSccConnectorRows G.toFinset ++ lifts G L
def routeInput (d : Word) (sorted : List Small) :=
  (readField d).2 ++ (readField d).1 ++ sorted.map pack

def routeClock := steinerUnaryGraphShortestPathMachine_polytime.time

theorem header (G : List (Arc n)) : (readField (graphWord G)).1 = key n :=
  congrArg Prod.fst (read_key n (rows G))

theorem wordPair (d : Arc n) : rows [d] = pair d := by
  rw [row_data,rows,List.append_nil]

theorem routeEq (M : List (Arc n)) (d : Arc n) :
    routeInput (pair d) (encodeSteinerUnaryGraphHopCodes M) =
      encodeSteinerUnaryGraphShortestPath M d.1 d.2 := by
  rw [routeInput,pair,read_key]
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,
    encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    List.map_replicate,List.map_cons,List.map_nil,key,units,List.append_assoc]
  rfl

theorem keys (path : Option (List (Arc n))) : (pathWord path).tail = rows (path.getD []) := by
  cases path with
  | none => rfl
  | some xs => exact rows_eq xs

theorem resultEq (path : Option (List (Arc n))) :
    encodeSteinerUnaryScoredPathAnswer (path.map (List.map steinerUnaryArcValues)) = pathWord path := by
  cases path <;> rfl

def routeRun (K : Arcs (Fin n)) (d : Arc n) :
    let input := routeInput (pair d) (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries K))
    TM2OutputsInTime steinerUnaryGraphShortestPathMachine input
      (some (pathWord (routePath K d.1 d.2))) (routeClock.eval input.length) := by
  dsimp only
  rw [routeEq,← resultEq,← steinerUnaryGraphShortestPathAnswer_canonical]
  have run := steinerUnaryGraphShortestPathMachine_polytime.outputsFun
    ⟨n,steinerPresentArcQueries K,d.1,d.2⟩
  simpa only [steinerUnaryGraphShortestPathMachine_polytime,routeClock,
    Equiv.refl,List.map_id_fun,id_eq] using run

theorem route_size (M : List (Arc n)) (d : Arc n) :
    (routeInput (pair d) (encodeSteinerUnaryGraphHopCodes M)).length =
      (pair d).length + (graphWord M).length := by
  rw [routeInput,pair,read_key,graph_eq]
  simp only [List.length_append]
  omega

def choice (G : List (Arc n)) (p : ℕ) (d : Arc n) (D : Arcs (Fin n)) (F : ℕ) :=
  knownBudgetPath (rule (OfflineScc.Q G)) D p F (projectDemand G.toFinset d)

theorem keyBound (G : List (Arc n)) (p : ℕ) (d : Arc n) (D : Arcs (Fin n)) (F : ℕ) :
    ((choice G p d D F).getD []).length ≤ n := by
  simpa only [choice,rule,Fintype.card_fin] using knownQuotaPath_length_le (OfflineScc.Q G).toFinset
    D p F (projectDemand G.toFinset d)

theorem mergeEq (G : List (Arc n)) (p : ℕ) (d : Arc n) (D : Arcs (Fin n)) (F : ℕ) :
    let A := choice G p d D F
    (merge G (A.getD [])).toFinset = connectors G.toFinset ∪ liftedArcs G.toFinset (pathArcs A) := by
  intro A
  have allowed : pathArcs A ⊆ (OfflineScc.Q G).toFinset :=
    knownQuotaPathArcs_subset _ _ _ _ _
  have eq : (OfflineScc.Q G).toFinset = condensation G.toFinset :=
    (steinerUnarySccCondensationRows_exact G).2
  rw [eq] at allowed
  exact steinerUnarySccLiftConnectors_edges G (A.getD []) fun e he =>
    (edge_condensation.mp (allowed (List.mem_toFinset.mpr he))).1

theorem mergeSize (G : List (Arc n)) (p : ℕ) (d : Arc n) (D : Arcs (Fin n)) (F : ℕ) :
    (merge G ((choice G p d D F).getD [])).length ≤ 2*n+n := by
  rw [merge,List.length_append]
  exact Nat.add_le_add (steinerSccConnectorRows_exact G.toFinset).2
    ((OfflineScc.liftLength _ _).trans (keyBound G p d D F))

end
end OnlineReachabilityPreservers.AssignmentController
