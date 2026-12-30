import OnlineReachabilityPreservers.AssignmentControlIndex
import OnlineReachabilityPreservers.AssignmentListRouteWork
import OnlineReachabilityPreservers.SteinerUnaryReverseCutRowsMachine

/-! The source version transposes the instance, then reverses both order
and orientation. Preserve the success marker even on a zero-edge path. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section


abbrev Swap (w z : Word) := TM2OutputsInTime steinerUnarySccSwapRowsMachine w (some z)
  (steinerUnarySccSwapRowsClock.eval w.length)
def swapRun (G : List (Arc n)) : Swap (rows G) (rows (G.map Prod.swap)) := by
  unfold Swap
  rw [← rows_eq,← rows_eq]
  exact steinerUnarySccSwapRowsMachine_run G

def reverseRun (G : List (Arc n)) :
    TM2OutputsInTime steinerUnaryReverseCutRowsMachine (rows G) (some (rows G.reverse))
      (3*(rows G).length+1) := by
  rw [← rows_eq,← rows_eq]
  exact steinerUnaryReverseCutRowsMachine_run G

theorem swappedLength (G : List (Arc n)) :
    (rows (G.map Prod.swap)).length = (rows G).length := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    simp only [List.map_cons,row_data,List.length_append,pair,Prod.fst_swap,Prod.snd_swap,ih]
    omega

theorem transposeSize (G : List (Arc n)) (S : List (Fin n)) (d : Arc n) (p : ℕ) :
    targetSize (G.map Prod.swap) S d.swap p = targetSize G S d p := by
  simp only [targetSize,size,graphWord,List.length_append,swappedLength,pair,Prod.fst_swap,Prod.snd_swap]
  omega

def reverseClock (clock : Polynomial ℕ) :=
  clock + C 64*(X+space+C 1)

structure Source (sink : Service) (g s d p output : Word) (time : ℕ) where
  edges : Word
  query : Word
  result : Word
  backward : Word
  oriented : Word
  t : ℕ
  transpose : Swap (readField g).2 edges
  request : Swap d query
  run : sink ((readField g).1 ++ edges) query p result t
  reverseOrder : TM2OutputsInTime steinerUnaryReverseCutRowsMachine result.tail
    (some backward) (3*result.tail.length+1)
  reverseEdges : Swap backward oriented
  restore : output = result.take 1 ++ oriented
  paid : t + 64*(g.length+d.length+p.length+s.length+result.tail.length+1) ≤ time

theorem restored (path : Option (List (Arc n))) :
    pathWord (reversePath path) =
      (pathWord path).take 1 ++ rows ((path.getD []).reverse.map Prod.swap) := by
  cases path with
  | none => rfl
  | some p =>
    change _ = [Sum.inl ()] ++ rows (p.reverse.map Prod.swap)
    rw [← rows_eq]
    rfl

def sourceOf {sink : Service} {clock : Polynomial ℕ} {G : List (Arc n)} {S : List (Fin n)}
    {d : Arc n} {p : ℕ} {path : Option (List (Arc n))}
    (run : sink (graphWord (G.map Prod.swap)) (pair d.swap) (units p) (pathWord path)
      (clock.eval (targetSize (G.map Prod.swap) S d.swap p)))
    (len : (path.getD []).length ≤ n) :
    Source sink (graphWord G) (rows (diagonal S)) (pair d) (units p)
      (pathWord (reversePath path)) ((reverseClock clock).eval (targetSize G S d p)) := by
  rw [transposeSize] at run
  refine ⟨rows (G.map Prod.swap),pair d.swap,pathWord path,rows (path.getD []).reverse,
    rows ((path.getD []).reverse.map Prod.swap),clock.eval (targetSize G S d p),?_,?_,?_,?_,swapRun _,restored _,?_⟩
  · rw [reading]; exact swapRun G
  · rw [← wordPair,← wordPair]; exact swapRun [d]
  · rw [header]; exact run
  · rw [keys]; exact reverseRun _
  · have hn := (targetLimits G S d p).1
    have bound := roomRows hn (path.getD []) (by omega)
    rw [keys,reverseClock,eval_add,eval_mul,eval_C,eval_add,eval_C,eval_add,eval_X]
    unfold targetSize size at *
    gcongr

def knownSourceRun (G : List (Arc n)) (S : List (Fin n)) (p : ℕ) (d : Arc n) (simple : S.Nodup) :
    Source (sinkService (rows (diagonal S))) (graphWord G) (rows (diagonal S)) (pair d) (units p)
      (pathWord (knownSourcePath G.toFinset S.toFinset p d))
      ((reverseClock sinkClock).eval (targetSize G S d p)) := by
  rw [knownSourcePath,← reverseArcList_toFinset]
  apply sourceOf (sink := sinkService _) (clock := sinkClock) (sinkRun _ S _ p simple)
  rw [knownSinkPath]
  exact (liftPath_length_le _ _ _).trans_eq (Fintype.card_fin _)

def indexedSourceRun (G : List (Arc n)) (S : List (Fin n)) (i : ℕ) (d : Arc n) (simple : S.Nodup) :
    let s := rows (diagonal S)
    Source (Indexed (sinkService s) (some s)) (graphWord G) s (pair d) (units i)
      (pathWord (indexedSourcePath G.toFinset S.toFinset i d))
      ((reverseClock (indexClock sinkClock)).eval (targetSize G S d i)) := by
  dsimp only
  rw [indexedSourcePath,← reverseArcList_toFinset]
  apply sourceOf (clock := indexClock sinkClock) (indexedSinkRun _ S i _ simple)
  rw [indexedSinkPath]
  exact (liftPath_length_le _ _ _).trans_eq (Fintype.card_fin _)

end
end OnlineReachabilityPreservers.AssignmentController
