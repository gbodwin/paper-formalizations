import OnlineReachabilityPreservers.OfflineSccSweep

/-! Outer control for Theorem 4. No projected data are supplied by the caller. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (Worker Port greedy divider)
abbrev Prepare := Worker 69 Symbol
abbrev Lift := Worker 68 Symbol
abbrev Slot := Fin 69 ⊕ Port ⊕ Fin 68 ⊕ Bool
instance : DecidableEq Slot := by
  letI : DecidableEq Port := greedy.kDecidableEq
  letI : DecidableEq (Fin 68 ⊕ Bool) := inferInstance
  letI : DecidableEq (Port ⊕ Fin 68 ⊕ Bool) := inferInstance
  exact inferInstanceAs (DecidableEq (Fin 69 ⊕ Port ⊕ Fin 68 ⊕ Bool))
def u : Fin 69 ↪ Slot := ⟨Sum.inl, Sum.inl_injective⟩
def v : Port ↪ Slot := ⟨fun i => .inr (.inl i), by intro i j e; simpa using e⟩
def w : Fin 68 ↪ Slot := ⟨fun i => .inr (.inr (.inl i)), by intro i j e; simpa using e⟩
def tmp : Slot := .inr (.inr (.inr false))
def out : Slot := .inr (.inr (.inr true))
def sep : Symbol := .inr (.inl false)
def input {n : ℕ} (G D : List (Arc n)) :=
  (rows D).reverse ++ divider :: (OfflineController.graphWord G ++ [sep])

private instance : Fintype greedy.Λ := greedy.ΛFin
private instance : Fintype greedy.σ := greedy.σFin

inductive Label (A : Prepare) (B : Lift) where
  | start | split
  | prep (l : A.L)
  | graphRev | graph | project
  | prune (l : greedy.Λ)
  | seed | archive | keysRev | keys
  | expand (l : B.L)
  | connectors | selected | emit | finish
  deriving Fintype

abbrev Reg (A : Prepare) (B : Lift) := Option Symbol × A.S × greedy.σ × B.S
variable (A : Prepare) (B : Lift)
def save (x : Option Symbol) : Reg A B := (x,A.init,greedy.initialState,B.init)
abbrev idle := save A B none

def preTag : StackMachineTag Symbol Symbol A.L (Label A B) A.S (Reg A B) where
  writeSymbol := id
  readSymbol := some
  writeRegister x := (none,x,greedy.initialState,B.init)
  readRegister r := r.2.1
  writeLabel := .prep
  read_written_symbol _ := rfl
  read_written_register _ := rfl

def coreTag : StackMachineTag Symbol Symbol greedy.Λ (Label A B) greedy.σ (Reg A B) where
  writeSymbol := id
  readSymbol := some
  writeRegister x := (none,A.init,x,B.init)
  readRegister r := r.2.2.1
  writeLabel := .prune
  read_written_symbol _ := rfl
  read_written_register _ := rfl

def liftTag : StackMachineTag Symbol Symbol B.L (Label A B) B.S (Reg A B) where
  writeSymbol := id
  readSymbol := some
  writeRegister x := (none,A.init,greedy.initialState,x)
  readRegister r := r.2.2.2
  writeLabel := .expand
  read_written_symbol _ := rfl
  read_written_register _ := rfl

def shift (i j : Slot) (diff : i ≠ j) (l k : Label A B) (prefixes : Word := [])
    (stop : Option Symbol := none) : StackPrefixMove Slot Symbol (Label A B) (Reg A B) where
  source := i
  destination := j
  apart := diff
  delimiter := stop
  insert := prefixes
  again := l
  after := some k
  initial := idle A B
  record := save A B
  read := Prod.fst
  read_record _ := rfl

def splitStage := shift A B (u 52) (u 63) (by decide) .split (.prep A.entry) [] (some divider)
def revGraph := shift A B (u 64) tmp (by decide) .graphRev .graph
def sendGraph := shift A B tmp (v greedy.k₀) (by decide) .graph .project [divider]
def sendPairs := shift A B (u 63) (v greedy.k₀) (by decide) .project (.prune greedy.main) [sep]
def archive := shift A B (u 53) (w 52) (by decide) .archive .keysRev
def revKeys := shift A B (v greedy.k₁) tmp (by decide) .keysRev .keys
def sendKeys := shift A B tmp (w 63) (by decide) .keys (.expand B.entry)
def collectBase := shift A B (w 42) tmp (by decide) .connectors .selected
def collectKeys := shift A B (w 64) tmp (by decide) .selected .emit
def emit := shift A B tmp out (by decide) .emit .finish

def ports : List Slot :=
  (List.finRange 69).map Sum.inl ++
  (List.finRange 12).map (fun i => Sum.inr (.inl (.inl i))) ++
  (List.finRange 38).map (fun i => Sum.inr (.inl (.inr (.inl i)))) ++
  (List.finRange 7).map (fun i => Sum.inr (.inl (.inr (.inr (.inl i))))) ++
  (List.finRange 5).map (fun i => Sum.inr (.inl (.inr (.inr (.inr i))))) ++
  (List.finRange 68).map (fun i => Sum.inr (.inr (.inl i))) ++ [tmp]

theorem ports_spec (i : Slot) : i ∈ ports ↔ i ≠ out := by
  rcases i with i | (i|i|i|i) | i | (_|_) <;> simp [ports,tmp,out]

def code : Label A B → Program Slot Symbol (Label A B) (Reg A B)
  | .start => peek (u 52) (fun _ => save A B) <|
      branch (fun r => decide (r.1 = some divider))
        (load (fun _ => idle A B) (goto fun _ => .finish))
        (load (fun _ => idle A B) (goto fun _ => .split))
  | .split => (splitStage A B).code
  | .prep l => StackIndexEmbedding.statement u ((preTag A B).returningStatement .graphRev (A.code l))
  | .graphRev => (revGraph A B).code
  | .graph => (sendGraph A B).code
  | .project => (sendPairs A B).code
  | .prune l => StackIndexEmbedding.statement v ((coreTag A B).returningStatement .seed (greedy.m l))
  | .seed => push (w 52) (fun _ => sep) (push (w 63) (fun _ => sep) (goto fun _ => .archive))
  | .archive => (archive A B).code
  | .keysRev => (revKeys A B).code
  | .keys => (sendKeys A B).code
  | .expand l => StackIndexEmbedding.statement w ((liftTag A B).returningStatement .connectors (B.code l))
  | .connectors => (collectBase A B).code
  | .selected => (collectKeys A B).code
  | .emit => (emit A B).code
  | .finish => Sweep.code (idle A B) (save A B) Prod.fst .finish ports

abbrev machine : FinTM2 where
  K := Slot
  k₀ := u 52
  k₁ := out
  Γ _ := Symbol
  Λ := Label A B
  σ := Reg A B
  main := .start
  initialState := idle A B
  m := code A B

end OnlineReachabilityPreservers.OfflineScc
