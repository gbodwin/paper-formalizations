import OnlineReachabilityPreservers.OfflineIndependence
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Theorem 4. A native decision stage of the offline deletion loop. -/

namespace OnlineReachabilityPreservers.OfflineNativeDecision

open StateTransition Turing Turing.TM2.Stmt

/-- Same stack alphabet and bit tags as the unary reachability batches. -/
abbrev Symbol := Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))
abbrev Word := List Symbol
def token (v : Option Bool) : Symbol := .inr (.inr (.inr v))
def flag (b : Bool) : Symbol := token (some b)

inductive Label where
  | scan (ok : Bool)
  | restore (ok : Bool)
  | drop (ok : Bool)
  | take (ok : Bool)
  | emit
  deriving Fintype

abbrev Register := Option Symbol × Option Symbol
private abbrev Code := StackMachineTag.Program (Fin 7) Symbol Label Register
private def idle : Register := (none,none)
private def move (i j : Fin 7) (apart : i ≠ j) (atLabel : Label) (next : Option Label) :
    StackPrefixMove (Fin 7) Symbol Label Register where
  source := i
  destination := j
  apart := apart
  delimiter := none
  insert := []
  again := atLabel
  after := next
  initial := idle
  record := fun r => (r,none)
  read := Prod.fst
  read_record _ := rfl

private def restore (ok : Bool) := move 2 0 (by decide) (.restore ok) (some (.drop ok))
private def keep (ok : Bool) := move (if ok then 4 else 3) 5 (by cases ok <;> decide)
  (.take ok) (some .emit)
private def emit := move 5 6 (by decide) .emit none
private def jump (l : Label) : Code := load (fun _ => idle) (goto fun _ => l)
private def readBit (r : Option Symbol) : Bool := decide (r = some (flag true))

/-- Stacks 0 and 1 contain original and trial flags. Stack 2 backs up the original.
Stacks 3 and 4 hold the current and trial graph. Stack 5 reverses the winner
for ordered output on stack 6. Either outcome consumes all the trial flags. -/
def program : Label → Code
  | .scan ok =>
    pop 0 (fun _ x => (x,none)) <|
      branch (fun r => r.1.isSome)
        (push 2 (fun r => r.1.getD default) <|
          pop 1 (fun r y => (r.1,y)) <|
            goto fun r => .scan (ok && (!readBit r.1 || readBit r.2)))
        (jump (.restore ok))
  | .restore ok => (restore ok).code
  | .drop ok =>
    pop (if ok then 3 else 4) (fun _ x => (x,none)) <|
      branch (fun r => r.1.isSome) (jump (.drop ok)) (jump (.take ok))
  | .take ok => (keep ok).code
  | .emit => emit.code

abbrev machine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 6
  Γ _ := Symbol
  Λ := Label
  σ := Register
  initialState := idle
  main := .scan true
  m := program

private abbrev Tapes := Fin 7 → Word
private def tapes (g t backup old trial tmp out : Word) : Tapes :=
  ![g,t,backup,old,trial,tmp,out]
private def cfg (l : Option Label) (a : Tapes) (r : Register := idle) : machine.Cfg :=
  ⟨l,r,a⟩
abbrev Run (s t : machine.Cfg) (k : ℕ) :=
  EvalsToInTime machine.step s (some t) k

def start (g t old trial : Word) := cfg (some (.scan true)) (tapes g t [] old trial [] [])
def halted (g answer : Word) := cfg none (tapes g [] [] [] [] [] answer)

private def one {s t : machine.Cfg} (h : machine.step s = some t) : Run s t 1 :=
  ⟨⟨1,h⟩,le_rfl⟩

private def seqRun {s t u : machine.Cfg} {k m : ℕ} (a : Run s t k) (b : Run t u m) :
    Run s u (k+m) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ a b

private theorem read_flag (b : Bool) : readBit (some (flag b)) = b := by cases b <;> rfl

private def readRow (ok x y : Bool) (g t backup old trial : Word) (r : Register) :
    Run (cfg (some (.scan ok)) (tapes (flag x::g) (flag y::t) backup old trial [] []) r)
      (cfg (some (.scan (ok && (!x || y)))) (tapes g t (flag x::backup) old trial [] [])
        (some (flag x),some (flag y))) 1 := by
  apply one
  let a := tapes (flag x::g) (flag y::t) backup old trial [] []
  have changeTapes : Function.update (Function.update (Function.update a 0 g) 2
      (flag x :: backup)) 1 t = tapes g t (flag x::backup) old trial [] [] := by
    funext i
    fin_cases i <;> rfl
  change some (⟨some (.scan (ok && (!readBit (some (flag x)) || readBit (some (flag y))))),
    (some (flag x),some (flag y)),Function.update (Function.update (Function.update a 0 g) 2
      (flag x :: backup)) 1 t⟩ : machine.Cfg) = _
  rw [changeTapes,read_flag,read_flag]
  rfl

private def endScan (ok : Bool) (backup old trial : Word) (r : Register) :
    Run (cfg (some (.scan ok)) (tapes [] [] backup old trial [] []) r)
      (cfg (some (.restore ok)) (tapes [] [] backup old trial [] [])) 1 := by
  apply one
  let a := tapes [] [] backup old trial [] []
  change some (cfg (some (.restore ok)) (Function.update a 0 [])) = _
  rw [show Function.update a 0 [] = a by funext i; fin_cases i <;> rfl]

private def scan {I : Type} (p q : I → Bool) (ds : List I) (ok : Bool)
    (backup old trial : Word) (r : Register) :
    Run (cfg (some (.scan ok)) (tapes (ds.map fun i => flag (p i))
      (ds.map fun i => flag (q i)) backup old trial [] []) r)
      (cfg (some (.restore (ok && ds.all fun i => !p i || q i)))
        (tapes [] [] ((ds.map fun i => flag (p i)).reverse ++ backup) old trial [] []))
      (ds.length+1) := by
  induction ds generalizing ok backup r with
  | nil => cases ok <;> exact endScan _ backup old trial r
  | cons i ds ih =>
    have a := readRow ok (p i) (q i) (ds.map fun j => flag (p j))
      (ds.map fun j => flag (q j)) backup old trial r
    have b := ih (ok && (!p i || q i)) (flag (p i)::backup) (some (flag (p i)),some (flag (q i)))
    simpa only [List.map_cons,List.all_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Bool.and_assoc,List.length_cons,Nat.add_comm 1] using seqRun a b

private def restoreRun (ok : Bool) (g old trial : Word) :
    Run (cfg (some (.restore ok)) (tapes [] [] g.reverse old trial [] []))
      (cfg (some (.drop ok)) (tapes g [] [] old trial [] [])) (g.length+1) := by
  let a := tapes [] [] g.reverse old trial [] []
  have run := (restore ok).runAll (host := program) rfl g.reverse a rfl rfl
  have res : (restore ok).afterTapes g.reverse [] a = tapes g [] [] old trial [] [] := by
    change Function.update (Function.update a 0 ([] ++ g.reverse.reverse ++ [])) 2 [] = _
    rw [List.reverse_reverse,List.nil_append,List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [res,List.length_reverse] at run
  exact run

private def ordered (ok : Bool) (g loser winner : Word) : Tapes :=
  if ok then tapes g [] [] loser winner [] [] else tapes g [] [] winner loser [] []

private def dropRun (ok : Bool) (g loser winner : Word) :
    Run (cfg (some (.drop ok)) (ordered ok g loser winner))
      (cfg (some (.take ok)) (ordered ok g [] winner)) (loser.length+1) := by
  induction loser with
  | nil =>
    apply one
    let a := ordered ok g [] winner
    have changeTapes : Function.update a (if ok then 3 else 4) [] = a := by
      funext i
      cases ok <;> fin_cases i <;> rfl
    cases ok <;>
      apply congrArg some <;>
      exact congrArg (fun v => cfg (some (.take _)) v) changeTapes
  | cons v rest ih =>
    have step : Run (cfg (some (.drop ok)) (ordered ok g (v::rest) winner))
        (cfg (some (.drop ok)) (ordered ok g rest winner)) 1 := by
      apply one
      let a := ordered ok g (v::rest) winner
      have changeTapes : Function.update a (if ok then 3 else 4) rest = ordered ok g rest winner := by
        funext i
        cases ok <;> fin_cases i <;> rfl
      cases ok <;>
        apply congrArg some <;>
        exact congrArg (fun w => cfg (some (.drop _)) w) changeTapes
    simpa only [List.length_cons,Nat.add_comm 1] using seqRun step ih

private def takeRun (ok : Bool) (g winner : Word) :
    Run (cfg (some (.take ok)) (ordered ok g [] winner))
      (cfg (some .emit) (tapes g [] [] [] [] winner.reverse [])) (winner.length+1) := by
  let a := ordered ok g [] winner
  have shape : a (keep ok).source = winner := by cases ok <;> rfl
  have run := (keep ok).runAll (host := program) rfl winner a shape rfl
  have res : (keep ok).afterTapes winner [] a = tapes g [] [] [] [] winner.reverse [] := by
    have empty : a 5 = [] := by cases ok <;> rfl
    change Function.update (Function.update a 5 ([] ++ winner.reverse ++ a 5)) (if ok then 4 else 3) [] = _
    rw [empty,List.nil_append,List.append_nil]
    funext i
    cases ok <;> fin_cases i <;> rfl
  rw [res] at run
  exact run

private def emitRun (g winner : Word) :
    Run (cfg (some .emit) (tapes g [] [] [] [] winner.reverse []))
      (halted g winner) (winner.length+1) := by
  let a := tapes g [] [] [] [] winner.reverse []
  have run := emit.runAll (host := program) rfl winner.reverse a rfl rfl
  have res : emit.afterTapes winner.reverse [] a = tapes g [] [] [] [] [] winner := by
    change Function.update (Function.update a 6 ([] ++ winner.reverse.reverse ++ [])) 5 [] = _
    rw [List.reverse_reverse,List.nil_append,List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [res,List.length_reverse] at run
  exact run

private def selectRun (ok : Bool) (g old trial : Word) :
    Run (cfg (some (.restore ok)) (tapes [] [] g.reverse old trial [] []))
      (halted g (if ok then trial else old)) (g.length + 2*(old.length+trial.length)+4) := by
  let winner := if ok then trial else old
  let loser := if ok then old else trial
  have a := restoreRun ok g old trial
  have order : tapes g [] [] old trial [] [] = ordered ok g loser winner := by cases ok <;> rfl
  rw [order] at a
  have total := seqRun (seqRun (seqRun a (dropRun ok g loser winner)) (takeRun ok g winner))
    (emitRun g winner)
  refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
  unfold winner loser
  cases ok <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

/-- The prepared decision stage. The original bits are restored in order,
and the selected graph word is returned unchanged, including row order. -/
def decideRun {I : Type} (p q : I → Bool) (ds : List I) (old trial : Word) :
    let g := ds.map fun i => flag (p i)
    let t := ds.map fun i => flag (q i)
    Run (start g t old trial)
      (halted g (if ds.all (fun i => !p i || q i) then trial else old))
      (2*ds.length + 2*(old.length+trial.length)+5) := by
  intro g t
  have a := scan p q ds true [] old trial idle
  rw [Bool.true_and,List.append_nil] at a
  have total := seqRun a (selectRun (ds.all fun i => !p i || q i) g old trial)
  refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
  simp only [g,List.length_map]
  omega

abbrev Arc (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

/-- Unary source and target, each terminated by its own boundary. -/
def rows : List (Arc n) → Word
  | [] => []
  | (s,t)::rest => List.replicate s.val (flag true) ++ token none ::
      (List.replicate t.val (flag true) ++ token none :: rows rest)

theorem rows_length (H : List (Arc n)) : (rows H).length ≤ 2*n*H.length := by
  induction H with
  | nil => simp [rows]
  | cons e rest ih =>
    obtain ⟨s,t⟩ := e
    simp only [rows,List.length_append,List.length_replicate,List.length_cons,Nat.mul_succ]
    omega

def bits (G D : List (Arc n)) : Word :=
  D.map fun d => flag (decide (d.1 ∈ reaches G.toFinset d.2))

def trialRows (H : List (Arc n)) (e : Arc n) := H.filter fun a => decide (e ≠ a)

theorem trial_set (H : List (Arc n)) (e : Arc n) :
    (trialRows H e).toFinset = H.toFinset.erase e := by
  ext a
  simp [trialRows,ne_comm,and_comm]

def nextRows (G D H : List (Arc n)) (e : Arc n) :=
  if serves G.toFinset (trialRows H e).toFinset D then trialRows H e else H

theorem next_set (G D H : List (Arc n)) (e : Arc n) :
    (nextRows G D H e).toFinset = removeIfSafe G.toFinset D H.toFinset e := by
  unfold nextRows removeIfSafe
  rw [trial_set]
  split
  · exact trial_set H e
  · rfl

theorem next_length (G D H : List (Arc n)) (e : Arc n) :
    (nextRows G D H e).length ≤ H.length := by
  unfold nextRows
  split
  · exact List.length_filter_le _ _
  · exact le_rfl

/-- Given the two ordered batch answers and the two row streams, this run
executes the complete comparison and selection, including both cleaning passes. -/
def decisionRun (G D H : List (Arc n)) (e : Arc n) :
    Run (start (bits G D) (bits (trialRows H e) D) (rows H) (rows (trialRows H e)))
      (halted (bits G D) (rows (nextRows G D H e))) (2*D.length+8*n*H.length+5) := by
  let trial := trialRows H e
  have run := decideRun (fun d : Arc n => decide (d.1 ∈ reaches G.toFinset d.2))
    (fun d => decide (d.1 ∈ reaches trial.toFinset d.2)) D (rows H) (rows trial)
  change Run _ (halted (bits G D) (if serves G.toFinset trial.toFinset D then
    rows trial else rows H)) (2*D.length+2*((rows H).length+(rows trial).length)+5) at run
  rw [← apply_ite rows] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have a := rows_length H
  have b := (rows_length trial).trans (Nat.mul_le_mul_left (2*n)
    (show trial.length ≤ H.length from List.length_filter_le _ _))
  simp only [Nat.mul_assoc] at a b ⊢
  omega

/-- Sum only the transitions of the actual decision calls on the successive live
graphs. Reachability, filtering, sorting and inter-call framing are separate. -/
def ticks (G D H : List (Arc n)) : List (Arc n) → ℕ
  | [] => 0
  | e::es => (decisionRun G D H e).steps + ticks G D (nextRows G D H e) es

theorem fold_spec (G D H E : List (Arc n)) :
    (E.foldl (nextRows G D) H).toFinset = prune G.toFinset D H.toFinset E ∧
    ticks G D H E ≤ E.length*(2*D.length+8*n*H.length+5) := by
  induction E generalizing H with
  | nil => simp [ticks,prune]
  | cons e es ih =>
    obtain ⟨correct,budget⟩ := ih (nextRows G D H e)
    rw [next_set] at correct
    refine ⟨correct,?_⟩
    have smaller := Nat.mul_le_mul_left (8*n) (next_length G D H e)
    have cost := Nat.mul_le_mul_left es.length (show
        2*D.length+8*n*(nextRows G D H e).length+5 ≤ 2*D.length+8*n*H.length+5 by omega)
    rw [ticks,List.length_cons]
    conv_rhs => rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (decisionRun G D H e).steps_le_m (budget.trans cost)

/-- In the exact order of offlinePrune, every decision restores the original
flags. The total comparison and graph selection time is polynomial. -/
theorem offline_decisions (G D : List (Arc n)) :
    let E := ((G.toFinset.image toLex).sort (· ≤ ·)).map ofLex
    (E.foldl (nextRows G D) G).toFinset = offlinePrune G.toFinset D ∧
    ticks G D G E ≤ G.length * (2*D.length+8*n*G.length+5) := by
  intro E
  obtain ⟨eq,bound⟩ := fold_spec G D G E
  have size : E.length ≤ G.length := by
    unfold E
    rw [List.length_map, Finset.length_sort]
    exact Finset.card_image_le.trans (List.toFinset_card_le G)
  exact ⟨eq,bound.trans (Nat.mul_le_mul_right _ size)⟩

/-- Apply the decision count to Theorem 4's actual quotient inputs. K may be
any duplicate-free enumeration of the condensation. Empty demand lists skip
the loop. Only the comparison and graph-selection stages are charged here. -/
theorem theorem4_decision_component (G D K : List (Arc n))
    (unique : K.Nodup) (quotient : K.toFinset = condensation G.toFinset) :
    let P := D.map (projectDemand G.toFinset)
    let E := ((K.toFinset.image toLex).sort (· ≤ ·)).map ofLex
    let H := (E.foldl (nextRows K P) K).toFinset
    (if D.isEmpty then ∅ else connectors G.toFinset ∪ liftedArcs G.toFinset H) =
      offlinePreserver G.toFinset D ∧
    (if D.isEmpty then 0 else ticks K P K E) ≤ G.length * (2*D.length+8*n*G.length+5) := by
  intro P E H
  obtain ⟨eq,bound⟩ := offline_decisions K P
  change H = offlinePrune K.toFinset P at eq
  rw [quotient] at eq
  have small : K.length ≤ G.length := by
    rw [← List.toFinset_card_of_nodup unique,quotient]
    unfold condensation
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (List.toFinset_card_le G))
  constructor
  · rw [eq]
    cases D <;> rfl
  · split
    · exact Nat.zero_le _
    · have plen : P.length = D.length := List.length_map _
      have factor : 2*P.length+8*n*K.length+5 ≤ 2*D.length+8*n*G.length+5 := by
        rw [plen]
        have shrink := Nat.mul_le_mul_left (8*n) small
        omega
      exact bound.trans (Nat.mul_le_mul small factor)

end OnlineReachabilityPreservers.OfflineNativeDecision
