import OnlineReachabilityPreservers.AssignmentControlSink
/-! Both starting quotas are computed from the unary input, then the
same first-covering-level machine drives the two indexed rules. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open NativeIndexQuota (quota need)
abbrev Service := Word → Word → Word → Word → ℕ → Type

inductive Start : ℕ → Option Word → ℕ → ℕ → Type where
  | pairwise (n : ℕ) (r : List Unit)
      (run : TM2OutputsInTime AssignmentRoot.machine (AssignmentRoot.u n) (some r) (6*n+4)) :
      Start n none (r.length+1) (6*n+4)
  | endpoints (n : ℕ) (s : Word) (r : List (Option Bool))
      (run : TM2OutputsInTime steinerUnaryQuotientMachine
        (encodeSteinerUnaryQuotient (n,fields s/2)) (some r) (6*(fields s/2+n+1)+8)) :
      Start n (some s) (max 1 r.length) (6*(fields s/2+n+1)+8)

def startPair (n : ℕ) : Start n none (pairwiseBase n) (6*n+4) := by
  have run := Start.pairwise n _ (AssignmentRoot.nativeRun n)
  rw [AssignmentRoot.u,List.length_replicate] at run
  exact run

def startSink (S : List (Fin n)) :
    Start n (some (rows (diagonal S))) (endpointBase n S.length) (6*(S.length+n+1)+8) := by
  let s := rows (diagonal S)
  let r := List.replicate (n/S.length) (some true)
  have call : TM2OutputsInTime steinerUnaryQuotientMachine
      (encodeSteinerUnaryQuotient (n,fields s/2)) (some r) (6*(fields s/2+n+1)+8) := by
    have len : (encodeSteinerUnaryQuotient (n,S.length)).length = S.length+n+1 := by
      change (List.replicate S.length (some true) ++ none :: List.replicate n (some true)).length = _
      simp [Nat.add_assoc]
    unfold s; rw [count,← len]
    exact steinerUnaryQuotientMachine_run (n,S.length)
  have run := Start.endpoints n s r call
  unfold s r at run; rw [count,List.length_replicate] at run
  exact run

structure Indexed (run : Service) (targets : Option Word) (g d i out : Word) (time : ℕ) where
  base : ℕ
  q : ℕ
  a : ℕ
  b : ℕ
  init : Start (dimension g) targets base a
  cover : TM2OutputsInTime NativeIndexQuota.machine (NativeIndexQuota.input base i.length)
    (some (quota q)) (10*(NativeIndexQuota.input base i.length).length)
  assign : run g d (units q) out b
  paid : a+10*(NativeIndexQuota.input base i.length).length+
    32*(g.length+d.length+i.length+base+q+1)+b ≤ time

def indexClock (sub : Polynomial ℕ) :=
  C 256*(X+C 1) + sub.comp (C 4*X+C 4)

theorem cap {base x : ℕ} (i : ℕ) (pos : 0 < base) (fit : base ≤ x+1) (idx : i ≤ x) :
    NativeIndexQuota.answer base i ≤ 2*x+2 := by
  have le := finalQuota_le pos (Nat.succ_pos i)
  rw [Nat.succ_sub_one] at le
  unfold NativeIndexQuota.answer
  omega

theorem indexCost (sub : Polynomial ℕ) (g d i base q a x y : ℕ)
    (fit : g+d+i ≤ x) (small : base ≤ x+1) (quotaBound : q ≤ 2*x+2)
    (start : a ≤ 12*x+14) (sizeOk : y ≤ 4*x+4) :
    a+10*(NativeIndexQuota.input base i).length+32*(g+d+i+base+q+1)+sub.eval y ≤
      (indexClock sub).eval x := by
  simp only [NativeIndexQuota.input,quota,need,List.length_append,List.length_cons,List.length_replicate,
    indexClock,eval_add,eval_mul,eval_comp,eval_C,eval_X]
  exact Nat.add_le_add (by omega) (monoClock sub sizeOk)

def indexedRun (G : List (Arc n)) (i : ℕ) (d : Arc n) :
    Indexed (Directed certify) none (graphWord G) (pair d) (units i)
      (pathWord (indexedPairPath G.toFinset i d)) ((indexClock directedClock).eval (size G d i)) := by
  let b := pairwiseBase n
  let q := NativeIndexQuota.answer b i
  have pos : 0 < b := Nat.succ_pos _
  obtain ⟨hn,_,hi⟩ := sizes G d i
  have fit : b ≤ size G d i + 1 := Nat.succ_le_succ ((Nat.sqrt_le_self n).trans hn)
  have bound : q ≤ 2*size G d i+2 := cap i pos fit hi
  refine ⟨b,q,6*n+4,directedClock.eval (size G d q),?_,?_,?_,?_⟩
  · rw [dim]; exact startPair n
  · rw [units,List.length_replicate]; exact NativeIndexQuota.nativeRun b i pos
  · rw [indexedPairPath,Fintype.card_fin]
    exact knownRun G q d
  · rw [units,List.length_replicate]
    apply indexCost _ _ _ _ _ _ _ _ _ _ fit bound (by omega)
    all_goals simp only [size,units,List.length_replicate] at *; omega

def sinkService (s : Word) : Service := fun g d p out t => Sink g s d p out t

def indexedSinkRun (G : List (Arc n)) (S : List (Fin n)) (i : ℕ) (d : Arc n) (simple : S.Nodup) :
    Indexed (sinkService (rows (diagonal S))) (some (rows (diagonal S)))
      (graphWord G) (pair d) (units i) (pathWord (indexedSinkPath G.toFinset S.toFinset i d))
      ((indexClock sinkClock).eval (targetSize G S d i)) := by
  let b := endpointBase n S.length
  let q := NativeIndexQuota.answer b i
  have pos : 0 < b := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  obtain ⟨hn,_,hi,hs,_⟩ := targetLimits G S d i
  have fit : b ≤ targetSize G S d i + 1 := by
    unfold b endpointBase
    have := Nat.div_le_self n S.length
    omega
  have bound : q ≤ 2*targetSize G S d i+2 := cap i pos fit hi
  refine ⟨b,q,6*(S.length+n+1)+8,sinkClock.eval (targetSize G S d q),?_,?_,?_,?_⟩
  · rw [dim]; exact startSink S
  · rw [units,List.length_replicate]; exact NativeIndexQuota.nativeRun b i pos
  · rw [indexedSinkPath,Fintype.card_fin,List.toFinset_card_of_nodup simple]
    have run := sinkRun G S d q simple
    rw [knownSinkPath,Fintype.card_fin,List.toFinset_card_of_nodup simple] at run
    exact run
  · rw [units,List.length_replicate]
    apply indexCost _ _ _ _ _ _ _ _ _ _ fit bound (by omega)
    all_goals simp only [targetSize,size,units,List.length_replicate] at *; omega

end
end OnlineReachabilityPreservers.AssignmentController
