import OnlineReachabilityPreservers.OfflineNativeOrder
import OnlineReachabilityPreservers.AssignmentListQuotaWork

/-! Theorem 5. A native trial of Algorithm 3 on the current purchased graph.
Every directed row contributes two field terminators, so the unary threshold
is encoded at twice its numerical value. -/
namespace OnlineReachabilityPreservers.AssignmentTrial
open OfflineNativeDecision (Symbol Word flag token rows Arc)
open StateTransition Turing Turing.TM2.Stmt StackIndexEmbedding
open StackMachineTag (Program)

abbrev Forward := OfflineController.Worker 94 Symbol
abbrev Port := Fin 94 ⊕ Fin 8
def child : Fin 94 ↪ Port := ⟨Sum.inl,Sum.inl_injective⟩
abbrev a (i : Fin 8) : Port := .inr i
abbrev units (k : ℕ) := List.replicate k (flag true)
def fields (s : Word) := (s.filter fun x => decide (x = token none)).length

structure Frame where
  work : Fin 94 → Word
  temp : Word := []
  old : Word := []
  new : Word := []
  quota : Word := []
  backup : Word := []
  budget : Word := []
  spent : Word := []
  answer : Word := []

def tapes (s : Frame) : Port → Word
  | .inl i => s.work i
  | .inr i => ![s.temp,s.old,s.new,s.quota,s.backup,s.budget,s.spent,s.answer] i

inductive Label (W : Forward) where
  | scan (after : Bool)
  | restore (after : Bool)
  | buy (l : W.L)
  | cancel | pay | reset | check
  deriving Fintype

abbrev Reg (W : Forward) := Option Symbol × W.S
variable (W : Forward)
def idle : Reg W := (none,W.init)
def save (x : Option Symbol) : Reg W := (x,W.init)
abbrev Code := Program Port Symbol (Label W) (Reg W)

def tag : StackMachineTag Symbol Symbol W.L (Label W) W.S (Reg W) where
  writeSymbol := id
  readSymbol := some
  writeRegister x := (none,x)
  readRegister := Prod.snd
  writeLabel := .buy
  read_written_symbol _ := rfl
  read_written_register _ := rfl

def move (i j : Port) (diff : i ≠ j) (l k : Label W) :
    StackPrefixMove Port Symbol (Label W) (Reg W) where
  source := i
  destination := j
  apart := diff
  delimiter := none
  insert := []
  again := l
  after := some k
  initial := idle W
  record := save W
  read := Prod.fst
  read_record _ := rfl

def restore (f : Bool) := move W (a 0) (child 8) (by decide) (.restore f)
  (if f then .cancel else .buy W.entry)
def reset := move W (a 4) (a 3) (by decide) .reset .cancel
def jump (l : Label W) : Code W := load (fun _ => idle W) (goto fun _ => l)
def answer (ok : Bool) : Code W := push (a 7) (fun _ => flag ok) (load (fun _ => idle W) halt)

def program : Label W → Code W
  | .scan f => pop (child 8) (fun _ => save W) <|
      branch (fun r => r.1.isSome)
        (push (a 0) (fun r => r.1.getD default) <|
          branch (fun r => decide (r.1 = some (token none)))
            (push (if f then a 2 else a 1) (fun _ => flag true) (jump W (.scan f)))
            (jump W (.scan f)))
        (jump W (.restore f))
  | .restore f => (restore W f).code
  | .buy l => statement child ((tag W).returningStatement (.scan true) (W.code l))
  | .cancel => pop (a 2) (fun _ => save W) <|
      branch (fun r => r.1.isSome)
        (pop (a 1) (fun _ => save W) <|
          branch (fun r => r.1.isSome) (jump W .cancel) (jump W .pay))
        (jump W .check)
  | .pay => pop (a 3) (fun _ => save W) <|
      branch (fun r => r.1.isSome)
        (push (a 4) (fun _ => flag true) (push (a 6) (fun _ => flag true) (jump W .pay)))
        (jump W .reset)
  | .reset => (reset W).code
  | .check => pop (a 6) (fun _ => save W) <|
      branch (fun r => r.1.isSome)
        (pop (a 5) (fun _ => save W) <|
          branch (fun r => r.1.isSome) (jump W .check) (answer W true))
        (answer W false)

abbrev machine : FinTM2 where
  K := Port
  k₀ := child 36
  k₁ := a 7
  Γ _ := Symbol
  Λ := Label W
  σ := Reg W
  main := .scan false
  initialState := idle W
  m := program W

def cfg (l : Option (Label W)) (s : Frame) : (machine W).Cfg := ⟨l,idle W,tapes s⟩
abbrev Run (l : Label W) (s : Frame) (k : Option (Label W)) (z : Frame) (time : ℕ) :=
  EvalsToInTime (machine W).step (cfg W (some l) s) (some (cfg W k z)) time

variable {W}
def chain {l j : Label W} {k : Option (Label W)} {x y z : Frame} {s t : ℕ}
    (left : Run W l x (some j) y s) (right : Run W j y k z t) : Run W l x k z (s+t) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

theorem set_work (s : Frame) (w : Word) :
    Function.update (tapes s) (child 8) w = tapes {s with work := Function.update s.work 8 w} := by
  funext i
  rcases i with j | j
  · fin_cases j <;> rfl
  · rfl

theorem set_temp (s : Frame) (w : Word) :
    Function.update (tapes s) (a 0) w = tapes {s with temp := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

theorem set_old (s : Frame) (w : Word) :
    Function.update (tapes s) (a 1) w = tapes {s with old := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

theorem set_new (s : Frame) (w : Word) :
    Function.update (tapes s) (a 2) w = tapes {s with new := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

theorem set_quota (s : Frame) (w : Word) :
    Function.update (tapes s) (a 3) w = tapes {s with quota := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

theorem set_backup (s : Frame) (w : Word) :
    Function.update (tapes s) (a 4) w = tapes {s with backup := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

theorem set_budget (s : Frame) (w : Word) :
    Function.update (tapes s) (a 5) w = tapes {s with budget := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

theorem set_spent (s : Frame) (w : Word) :
    Function.update (tapes s) (a 6) w = tapes {s with spent := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

theorem set_answer (s : Frame) (w : Word) :
    Function.update (tapes s) (a 7) w = tapes {s with answer := w} := by
  funext i
  rcases i with j | j
  · rfl
  · fin_cases j <;> rfl

end OnlineReachabilityPreservers.AssignmentTrial
