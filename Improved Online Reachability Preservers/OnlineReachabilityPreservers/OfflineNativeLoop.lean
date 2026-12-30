import OnlineReachabilityPreservers.OfflineNativeRound

/-! The greedy loop, correctness invariant and cumulative native cost. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
variable (C : Sorter) (B : Batch)


variable {n m T : ℕ}

def finalRows (G qs : List (Arc n)) : List (Arc n) → List (Arc n) → List (Arc n)
  | [], kept => kept
  | e::pending, kept => finalRows G qs pending (keepRow G qs pending kept e ++ kept)

/-- Earlier retained rows and the unvisited suffix are disjoint. Moving the
current arc between them changes only its position, never the deletion test. -/
theorem finalRows_spec (G qs pending kept : List (Arc n)) (unique : (kept++pending).Nodup) :
    (finalRows G qs pending kept).Nodup ∧
    (finalRows G qs pending kept).toFinset = prune G.toFinset qs (kept++pending).toFinset pending := by
  induction pending generalizing kept with
  | nil => simpa [finalRows,prune] using unique
  | cons e es ih =>
    have ordered : (e::(kept++es)).Nodup := (List.perm_middle (a := e) (l₁ := kept) (l₂ := es)).nodup_iff.mp unique
    obtain ⟨absent,simple⟩ := List.nodup_cons.mp ordered
    have setEq : (kept++e::es).toFinset = insert e (kept++es).toFinset := by
      ext a
      simp
    have erase : (kept++e::es).toFinset.erase e = (kept++es).toFinset := by
      rw [setEq,Finset.erase_insert (by simpa using absent)]
    let newer := keepRow G qs es kept e ++ kept
    have step : (newer++es).Nodup ∧ (newer++es).toFinset =
        removeIfSafe G.toFinset qs (kept++e::es).toFinset e := by
      unfold newer keepRow removeIfSafe
      rw [erase]
      split
      · exact ⟨simple,rfl⟩
      · rw [setEq]
        exact ⟨ordered,List.toFinset_cons⟩
    have recStep := ih newer step.1
    rw [step.2] at recStep
    exact recStep

def order (G : List (Arc n)) : List (Arc n) :=
  ((G.toFinset.image toLex).sort (· ≤ ·)).map ofLex

theorem order_spec (G : List (Arc n)) :
    (order G).Nodup ∧ (order G).toFinset = G.toFinset ∧ (order G).length ≤ G.length := by
  unfold order
  refine ⟨(Finset.sort_nodup _ _).map ofLex.injective,?_,?_⟩
  · ext ⟨u,v⟩
    simp
  · rw [List.length_map, Finset.length_sort]
    exact Finset.card_image_le.trans (List.toFinset_card_le G)

def result (G qs : List (Arc n)) := finalRows G qs (order G) []

theorem result_spec (G qs : List (Arc n)) :
    (result G qs).Nodup ∧ (result G qs).toFinset = offlinePrune G.toFinset qs := by
  obtain ⟨unique,eq,_⟩ := order_spec G
  have correct := finalRows_spec G qs (order G) [] unique
  rw [List.nil_append,eq] at correct
  exact correct

noncomputable section

def loopRun (G qs pending kept : List (Arc n))
    (cap : kept.length + pending.length ≤ m) (batch : BatchBound B qs m T) :
    Run C B .next (live qs pending kept (bits G qs) []) none
      (live qs [] (finalRows G qs pending kept) (bits G qs) [])
      (pending.length*perTrial n m qs.length T+1) := by
  induction pending generalizing kept with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨⟨1,rfl⟩,le_rfl⟩
  | cons e es ih =>
    rw [List.length_cons] at cap
    let newer := keepRow G qs es kept e ++ kept
    have size : newer.length + es.length ≤ m := by
      unfold newer keepRow
      split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
    have step := trialRun C B G qs es kept e (by omega : kept.length + es.length ≤ m) batch
    have total := chain step (ih newer size)
    rw [List.length_cons,Nat.succ_mul]
    refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
    omega

def totalTime (n m p S T : ℕ) :=
  S+(n+1)+(phase n m p T + 2*p+2) + (m*perTrial n m p T+1)

def beginState (G qs : List (Arc n)) : Frame := {raw := graphWord G, demands := queue qs}
def endState (G qs : List (Arc n)) : Frame := live qs [] (result G qs) (bits G qs) []

/-- The live program starts with the directed input and query tapes, computes
its original flags once, and terminates with the selected graph on a 2. -/
def fullRun (G qs : List (Arc n)) {S : ℕ}
    (sort : Run C B (.sort C.entry) (beginState G qs) (some .header)
      {pending := graphWord (order G), demands := queue qs} S)
    (batch : BatchBound B qs G.length T) :
    Run C B (.sort C.entry) (beginState G qs) none (endState G qs)
      (totalTime n G.length qs.length S T) := by
  obtain ⟨_,eq,cap⟩ := order_spec G
  have head := headerRun C B n (queue qs) (rows (order G))
  have first := firstRun C B qs (order G) cap batch
  have same : bits (order G) qs = bits G qs := by simp only [bits,eq]
  rw [same] at first
  have loop := loopRun C B G qs (order G) [] (by simpa using cap :
    ([] : List (Arc n)).length+(order G).length ≤ G.length) batch
  have all := chain (chain (chain sort head) first) loop
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  unfold totalTime
  exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ cap)) _

end

end OnlineReachabilityPreservers.OfflineController
