import OnlineReachabilityPreservers.OfflineNativeMount

/-! Actual trial preparation, reachability, selection and advancement in the loop. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
variable (C : Sorter) (B : Batch)

noncomputable section
variable {n m T : ℕ}

theorem rows_append (x y : List (Arc n)) : rows (x++y) = rows x ++ rows y := by
  induction x with
  | nil => rfl
  | cons e x ih =>
    obtain ⟨s,t⟩ := e
    simp only [List.cons_append,rows,ih,List.append_assoc]

theorem headLength (n : ℕ) : (prefixWord n).length = n+1 := by simp [prefixWord,tally]
theorem flagsLength (g qs : List (Arc n)) : (bits g qs).length = qs.length := by simp [bits]

def live (qs pending kept : List (Arc n)) (base edge : Word) : Frame :=
  {pending := rows pending, kept := rows kept, header := (prefixWord n).reverse,
   demands := queue qs, base, edge}

/-- Uniform bound on the word lengths used by a call. -/
def width (n m p : ℕ) := n + 2*n*m + 2*n*p + p + 2
def phase (n m p T : ℕ) := 10*width n m p + T + 20

abbrev BatchBound (qs : List (Arc n)) (m T : ℕ) :=
  ∀ xs : List (Arc n), xs.length ≤ m → BatchRun B (queue qs) (graphWord xs) (bits xs qs) T

def queryRun (qs pending kept : List (Arc n)) (base edge : Word) (first : Bool)
    (cap : kept.length + pending.length ≤ m) (batch : BatchBound B qs m T) :
    Run C B (.copy first .pending) (live qs pending kept base edge) (some (.reverseBits first))
      {(live qs pending kept base edge) with answer := bits (kept++pending) qs}
      (phase n m qs.length T) := by
  let s := live qs pending kept base edge
  let graph := graphWord (kept++pending)
  let ans := bits (kept++pending) qs
  have setup := prepRun C B first s rfl rfl rfl rfl
  have layout : s.header.reverse ++ (s.kept ++ s.pending) = graph := by
    simp only [s,live,graph,graphWord,List.reverse_reverse,rows_append]
  rw [layout] at setup
  have call := batchCall C B first s (batch (kept++pending) (by simpa only [List.length_append] using cap))
  have clear := wipeRun C B first {s with answer := ans} graph
  have total := chain (chain setup call) clear
  refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
  have len := OfflineNativeDecision.rows_length (kept++pending)
  rw [rows_append,List.length_append,List.length_append] at len
  have lim := len.trans (Nat.mul_le_mul_left (2*n) cap)
  have demands := OfflineNativeDecision.rows_length qs
  simp only [s,live,phase,width,graph,graphWord,List.length_append,List.length_reverse,
    rows_append,headLength,queue,List.length_cons,List.length_nil]
  omega

def firstRun (qs G : List (Arc n)) (cap : G.length ≤ m) (batch : BatchBound B qs m T) :
    Run C B (.copy true .pending) (live qs G [] [] []) (some .next)
      (live qs G [] (bits G qs) []) (phase n m qs.length T + 2*qs.length+2) := by
  have prep := queryRun C B qs G [] [] [] true (by simpa using cap : ([] : List (Arc n)).length + G.length ≤ m)
    batch
  have out := route_base C B (live qs G [] [] []) (bits G qs) rfl rfl
  rw [flagsLength] at out
  rw [Nat.add_assoc]
  exact chain prep out

def keepRow (G qs pending kept : List (Arc n)) (e : Arc n) : List (Arc n) :=
  if serves G.toFinset (kept++pending).toFinset qs then [] else [e]

def perTrial (n m p T : ℕ) := phase n m p T + 4*p + 8*n + 10

def trialRun (G qs pending kept : List (Arc n)) (e : Arc n)
    (cap : kept.length + pending.length ≤ m) (batch : BatchBound B qs m T) :
    let base := bits G qs
    let next := keepRow G qs pending kept e ++ kept
    Run C B .next (live qs (e::pending) kept base []) (some .next)
      (live qs pending next base []) (perTrial n m qs.length T) := by
  intro base next
  let edge := (rows [e]).reverse
  let s := live qs pending kept base edge
  let cand := kept++pending
  let trial := bits cand qs
  let selected := rows (keepRow G qs pending kept e)
  have before : rows (e::pending) = rows [e] ++ rows pending := rows_append [e] pending
  have pop : Run C B .next (live qs (e::pending) kept base []) (some (.copy false .pending)) s
      ((rows [e]).length+1) := by
    unfold live
    rw [before]
    exact popRun C B e (rows pending) (rows kept) (prefixWord n).reverse (queue qs) base
  have form := queryRun C B qs pending kept base edge false cap batch
  have route := route_trial C B s trial rfl rfl
  have compare : OfflineNativeDecision.Run (OfflineNativeDecision.start base trial edge [])
      (OfflineNativeDecision.halted base selected.reverse) (2*qs.length + 2*(edge.length+([] : Word).length)+5) := by
    have run := OfflineNativeDecision.decideRun
      (fun j : Arc n => decide (j.1 ∈ reaches G.toFinset j.2))
      (fun j => decide (j.1 ∈ reaches cand.toFinset j.2)) qs edge []
    have choose : selected.reverse = if serves G.toFinset cand.toFinset qs then [] else edge := by
      unfold selected keepRow
      unfold cand
      split <;> rfl
    rw [choose]
    exact run
  have check := chooseCall C B s base trial edge selected.reverse compare
  have save := commitRun C B (live qs pending kept base []) selected
  have total := chain (chain (chain (chain pop form) route) check) save
  have nextEq : rows next = selected ++ rows kept := rows_append _ _
  have result : live qs pending next base [] =
      {(live qs pending kept base []) with chosen := [], kept := selected ++ rows kept} := by
    simp only [live,nextEq]
  rw [result]
  refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
  have len : (rows [e]).length ≤ 2*n := by simpa using OfflineNativeDecision.rows_length [e]
  have win : selected.length ≤ 2*n := by
    unfold selected keepRow
    split
    · exact Nat.zero_le _
    · exact len
  simp only [trial,edge,List.length_reverse,List.length_nil,flagsLength,perTrial]
  omega

end

end OnlineReachabilityPreservers.OfflineController
