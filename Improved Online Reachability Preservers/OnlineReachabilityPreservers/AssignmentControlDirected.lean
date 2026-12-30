import OnlineReachabilityPreservers.AssignmentControlRoute
import OnlineReachabilityPreservers.PairwiseNonAdaptive
/-! Composition on original graphs. The only external streams are the graph,
the request, and the quota. The output is an ordered original path. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open OfflineController (pack Small prefixWord rows_append)
open OfflineScc (prepare expand sep PrepRun LiftRun Left Right Q prepared lifted)

def auxiliary :=
  steinerFinTM2PushBound steinerUnarySccDemandReadyMachine +
  steinerFinTM2PushBound steinerUnarySccLiftConnectorsMachine +
  steinerFinTM2PushBound steinerUnaryArcEnumerationMachine +
  steinerFinTM2PushBound steinerUnaryCanonicalGraphWordMachine +
  steinerFinTM2PushBound steinerUnaryGraphShortestPathMachine

/-- Allow 32 full passes over each of 256 streams, with growth charged
to the fixed workers. The nested search has its own transfer charges. -/
def total (w t : ℕ) := t + 8192*(w+1+(auxiliary+1)*t)

abbrev Selector := Word → Word → Word → Word → Word → Word → ℕ → Type

structure Directed (select : Selector) (g d p output : Word) (time : ℕ) where
  pre : Left
  post : Right
  allPairs : List (Option Bool)
  budgetWord : Word
  selected : Word
  raw : List Small
  sorted : List Small
  a : ℕ
  b : ℕ
  c : ℕ
  l : ℕ
  s : ℕ
  r : ℕ
  project : PrepRun prepare (g ++ [sep]) d pre a
  enumerate : TM2OutputsInTime steinerUnaryArcEnumerationMachine
    (encodeSteinerUnaryArcEnumerationInput ((readField g).1.length-1)) (some allPairs) b
  plan : select (pre 64) p (pre 63) (allPairs.map token) budgetWord selected c
  lift : LiftRun expand (g ++ [sep]) (selected.tail ++ [sep]) post l
  combine : raw.map pack = (readField g).1 ++ (post 42 ++ post 64)
  normalize : TM2OutputsInTime steinerUnaryCanonicalGraphWordMachine raw (some sorted) s
  route : TM2OutputsInTime steinerUnaryGraphShortestPathMachine (routeInput d sorted)
    (some output) r
  paid : total (g.length+d.length+p.length) (a+b+c+l+s+r) ≤ time

def enumClock : Polynomial ℕ := C 2*X^3+C 5*X^2+C 6*X+C 3
def stream := space+space+C 1
def workers := steinerUnarySccDemandReadyClock.comp stream + enumClock + searchBound +
    steinerUnarySccLiftConnectorsClock.comp stream + steinerUnaryCanonicalGraphWordClock.comp space +
    routeClock.comp stream
def directedClock : Polynomial ℕ := workers + C 8192*(X+C 1+C (auxiliary+1)*workers)
def size (G : List (Arc n)) (d : Arc n) (p : ℕ) :=
  (graphWord G).length + (pair d).length + (units p).length

theorem reading (G : List (Arc n)) :
    readField (graphWord G) = (key n,rows G) := read_key n _
theorem cardinal (G : List (Arc n)) : (readField (graphWord G)).1.length-1 = n := by
  simp [reading,key,units]

theorem sizes (G : List (Arc n)) (d : Arc n) (p : ℕ) :
    n ≤ size G d p ∧ G.length ≤ size G d p ∧ p ≤ size G d p := by
  have := (OfflineController.rows_complete G).1
  simp only [size,graphWord,List.length_append,OfflineController.headLength,units,List.length_replicate]
  omega

theorem total_le (x t : ℕ) (le : t ≤ workers.eval x) : total x t ≤ directedClock.eval x := by
  simp only [directedClock,eval_add,eval_X,eval_mul,eval_C,total]
  gcongr

theorem total_le_scaled {s x : ℕ} (h : s ≤ x) {t : ℕ} (le : t ≤ workers.eval x) :
    total s t ≤ directedClock.eval x := by
  apply le_trans _ (total_le x t le)
  unfold total; gcongr

theorem clock {G L M : List (Arc n)} {d : Arc n} {p x cost : ℕ} (fits : size G d p ≤ x) (core : cost ≤ searchBound.eval x)
    (keysOk : L.length ≤ n)
    (mergeOk : M.length ≤ 2*n+n) :
    let Z := steinerPresentArcQueries M.toFinset
    total (size G d p) (
      steinerUnarySccDemandReadyClock.eval ((OfflineScc.rawGraph G).length+(rows [d]).length) +
      (2*n^3+5*n^2+6*n+3) + cost +
      steinerUnarySccLiftConnectorsClock.eval ((OfflineScc.rawGraph G).length+(rows L).length) +
      steinerUnaryCanonicalGraphWordClock.eval (encodeSteinerUnaryGraphHopCodes M).length +
      routeClock.eval (routeInput (pair d) (encodeSteinerUnaryGraphHopCodes Z)).length)
      ≤ directedClock.eval x := by
  intro Z
  obtain ⟨hn,hg,_⟩ := sizes G d p
  replace hn := hn.trans fits
  replace hg := hg.trans fits
  have fit : M.length ≤ x*x+x+2 := by nlinarith
  have zfit : Z.length ≤ x*x+x+2 := by
    rw [show Z = _ from rfl,steinerPresentArcQueries_length]
    exact (List.toFinset_card_le _).trans fit
  have raw : (OfflineScc.rawGraph G).length ≤ space.eval x+1 := by
    rw [OfflineScc.rawGraph,List.length_append]
    exact Nat.add_le_add_right (roomGraph hn G (by omega)) 1
  have pairFits := roomPair hn d
  have first : (OfflineScc.rawGraph G).length+(rows [d]).length ≤ stream.eval x := by
    rw [wordPair,stream,eval_add,eval_C,eval_add]; omega
  have last : (OfflineScc.rawGraph G).length+(rows L).length ≤ stream.eval x := by
    have := roomRows hn L (by omega)
    rw [stream,eval_add,eval_C,eval_add]; omega
  have sorts : (encodeSteinerUnaryGraphHopCodes M).length ≤ space.eval x := by
    have h := roomGraph hn M fit
    rwa [← graph_eq,List.length_map] at h
  have endSize : (routeInput (pair d) (encodeSteinerUnaryGraphHopCodes Z)).length ≤ stream.eval x := by
    have := roomGraph hn Z zfit
    rw [route_size,stream,eval_add,eval_C,eval_add]; omega
  have en : 2*n^3+5*n^2+6*n+3 ≤ enumClock.eval x := by
    simp only [enumClock,eval_add,eval_C,eval_mul,eval_pow,eval_X]; gcongr
  apply total_le_scaled fits
  simp only [workers,eval_add,eval_comp]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (monoClock _ first) en) core) (monoClock _ last))
      (monoClock _ sorts)) (monoClock _ endSize)

def runWith {select : Selector} (G : List (Arc n)) (p : ℕ) (d : Arc n)
    (D : Arcs (Fin n)) (F x cost : ℕ) (fits : size G d p ≤ x)
    (core : cost ≤ searchBound.eval x)
    (plan : select (graphWord (Q G)) (units p) (pair (projectDemand G.toFinset d))
      (rows (steinerAllArcQueries n)) (units (2*F)) (pathWord (choice G p d D F)) cost) :
    Directed select (graphWord G) (pair d) (units p)
      (pathWord (liftPath G.toFinset d (choice G p d D F))) (directedClock.eval x) := by
  let e := projectDemand G.toFinset d
  let L := (choice G p d D F).getD []
  let M := merge G L
  let sorted := steinerPresentArcQueries M.toFinset
  refine ⟨prepared G [d],lifted G L,steinerUnaryArcEnumerationAnswer n,units (2*F),
    pathWord (choice G p d D F),encodeSteinerUnaryGraphHopCodes M,
    encodeSteinerUnaryGraphHopCodes sorted,
    steinerUnarySccDemandReadyClock.eval ((OfflineScc.rawGraph G).length+(rows [d]).length),
    2*n^3+5*n^2+6*n+3,cost,
    steinerUnarySccLiftConnectorsClock.eval ((OfflineScc.rawGraph G).length+(rows L).length),
    steinerUnaryCanonicalGraphWordClock.eval (encodeSteinerUnaryGraphHopCodes M).length,
    routeClock.eval (routeInput (pair d) (encodeSteinerUnaryGraphHopCodes sorted)).length,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← wordPair]
    exact OfflineScc.prepRun G [d]
  · rw [cardinal]
    exact steinerUnaryArcEnumerationMachine_run n
  · have same : OfflineScc.P G [d] = [e] := steinerUnarySccProjectedDemandRows_eq G [d]
    have enum : (steinerUnaryArcEnumerationAnswer n).map token = rows (steinerAllArcQueries n) :=
      rows_eq _
    rw [OfflineScc.prepQ,OfflineScc.prepP,same,wordPair,enum]
    exact plan
  · rw [keys]
    exact OfflineScc.liftsRun G L
  · rw [graph_eq,header,OfflineScc.liftC,OfflineScc.liftR,← rows_append]
    rfl
  · exact steinerUnaryCanonicalGraphWordMachine_run M
  · have out := routeRun M.toFinset d
    have eq : M.toFinset = _ := mergeEq G p d D F
    unfold liftPath
    rw [← eq]
    exact out
  · exact clock (G := G) (d := d) (p := p) fits core (keyBound G p d D F) (mergeSize G p d D F)

def certify : Selector := fun g p d q b a t =>
  Search g p d q (units (fields (readField g).2)) [] b a t

def knownRun (G : List (Arc n)) (p : ℕ) (d : Arc n) :
    Directed certify (graphWord G) (pair d) (units p) (pathWord (knownPairPath G.toFinset p d))
      (directedClock.eval (size G d p)) := by
  obtain ⟨hn,hg,hp⟩ := sizes G d p
  have m := (OfflineScc.lengths G [d]).1.trans hg
  have core : ((Q G).length+1)*attemptBound.eval (size G d p) ≤ searchBound.eval (size G d p) := by
    rw [searchBound,eval_mul,eval_add,eval_X,eval_C]; gcongr
  have eq : knownPairPath G.toFinset p d =
      liftPath G.toFinset d (choice G p d Finset.univ (price (Q G) p)) := by
    have same : (Q G).toFinset = condensation G.toFinset := (steinerUnarySccCondensationRows_exact G).2
    unfold choice price rule
    rw [same]
    rfl
  rw [eq]
  apply runWith G p d _ _ _ _ le_rfl core
  unfold certify
  rw [reading]
  exact searchRun hn m hp (steinerUnarySccCondensationRows_exact G).1 _

end
end OnlineReachabilityPreservers.AssignmentController
