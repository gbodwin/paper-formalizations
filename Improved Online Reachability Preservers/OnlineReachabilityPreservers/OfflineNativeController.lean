import OnlineReachabilityPreservers.OfflineNativeDecision
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Finite control for offline deletion. Each worker returns to a specified
label. The untouched input graph is queried once, then each live trial once. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
abbrev D := OfflineNativeDecision.machine
abbrev Small := Bool ⊕ Option Bool

structure Worker (k : ℕ) (A : Type) where
  L : Type
  S : Type
  [labels : Fintype L]
  [regs : Fintype S]
  entry : L
  init : S
  code : L → Program (Fin k) A L S

attribute [instance] Worker.labels Worker.regs

abbrev Sorter := Worker 12 Small
abbrev Batch := Worker 38 Symbol
abbrev Port := Fin 12 ⊕ Fin 38 ⊕ Fin 7 ⊕ Fin 5
def c : Fin 12 ↪ Port := ⟨Sum.inl, Sum.inl_injective⟩
def b : Fin 38 ↪ Port := ⟨fun i => .inr (.inl i), by intro i j e; simpa using e⟩
def d : Fin 7 ↪ Port := ⟨fun i => .inr (.inr (.inl i)), by intro i j e; simpa using e⟩
def a : Fin 5 ↪ Port := ⟨fun i => .inr (.inr (.inr i)), by intro i j e; simpa using e⟩

/-- Only the listed ports are live between subroutines. -/
structure Frame where
  pending : Word := []
  raw : Word := []
  query : Word := []
  graph : Word := []
  answer : Word := []
  base : Word := []
  trial : Word := []
  edge : Word := []
  chosen : Word := []
  header : Word := []
  demands : Word := []
  kept : Word := []
  scratch : Word := []
  tmp : Word := []

def tapes (f : Frame) : Port → Word
  | .inl i => if i=0 then f.pending else if i=5 then f.raw else []
  | .inr (.inl i) => if i=0 then f.query else if i=3 then f.graph else if i=37 then f.answer else []
  | .inr (.inr (.inl i)) => ![f.base, f.trial, [], f.edge, [], [], f.chosen] i
  | .inr (.inr (.inr i)) => ![f.header, f.demands, f.kept, f.scratch, f.tmp] i

inductive Part where
  | pending | kept | header | demands
  deriving DecidableEq

instance : Fintype Part where
  elems := {.pending,.kept,.header,.demands}
  complete p := by cases p <;> decide

inductive Label (C : Sorter) (B : Batch) where
  | sort (l : C.L)
  | header | next | source | target
  | copy (first : Bool) (p : Part)
  | restore (first : Bool) (p : Part)
  | send (first : Bool) (p : Part)
  | reach (first : Bool) (l : B.L)
  | wipe (first : Bool)
  | reverseBits (first : Bool)
  | deliver (first : Bool)
  | compare (l : OfflineNativeDecision.Label)
  | commit
  deriving Fintype

abbrev Reg (C : Sorter) (B : Batch) := Option Symbol × C.S × B.S × OfflineNativeDecision.Register
abbrev Code (C : Sorter) (B : Batch) := Program Port Symbol (Label C B) (Reg C B)
variable (C : Sorter) (B : Batch)
def idle : Reg C B := (none,C.init,B.init,D.initialState)
def pack (x : Small) : Symbol := .inr (.inr x)
def sortTag : StackMachineTag Small Symbol C.L (Label C B) C.S (Reg C B) where
  writeSymbol := pack
  readSymbol
    | .inr (.inr x) => some x
    | _ => none
  writeRegister x := (none,x,B.init,D.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .sort
  read_written_symbol _ := rfl
  read_written_register _ := rfl

def batchTag (first : Bool) : StackMachineTag Symbol Symbol B.L (Label C B) B.S (Reg C B) where
  writeSymbol := id
  readSymbol := some
  writeRegister x := (none,C.init,x,D.initialState)
  readRegister := fun r => r.2.2.1
  writeLabel := .reach first
  read_written_symbol _ := rfl
  read_written_register _ := rfl

def decisionTag : StackMachineTag Symbol Symbol OfflineNativeDecision.Label (Label C B)
    OfflineNativeDecision.Register (Reg C B) where
  writeSymbol := id
  readSymbol := some
  writeRegister x := (none,C.init,B.init,x)
  readRegister := fun r => r.2.2.2
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

def move (i j : Port) (ne : i ≠ j) (again after : Label C B) (field : Bool := false) :
    StackPrefixMove Port Symbol (Label C B) (Reg C B) where
  source := i
  destination := j
  apart := ne
  delimiter := if field then some (token none) else none
  insert := if field then [token none] else []
  again := again
  after := some after
  initial := idle C B
  record := fun x => (x,C.init,B.init,D.initialState)
  read := Prod.fst
  read_record _ := rfl

def readHeader := move C B (c 0) (a 0) (by decide) .header (.copy true .pending) true
def readSource := move C B (c 0) (d 3) (by decide) .source .target true
def readTarget := move C B (c 0) (d 3) (by decide) .target (.copy false .pending) true
def reverseBits (f : Bool) := move C B (b 37) (a 4) (by decide) (.reverseBits f) (.deliver f)
def deliver (f : Bool) := move C B (a 4) (if f then d 0 else d 1)
  (by cases f <;> decide) (.deliver f) (if f then .next else .compare D.main)
def commit := move C B (d 6) (a 2) (by decide) .commit .next

def sourcePort : Part → Port
  | .pending => c 0
  | .kept => a 2
  | .header => a 0
  | .demands => a 1

def outputPort : Part → Port
  | .header => b 3
  | _ => a 4

def copy (f : Bool) (p : Part) : StackWordCopy Port Symbol (Label C B) (Reg C B) where
  source := sourcePort p
  scratch := a 3
  destination := outputPort p
  source_scratch := by cases p <;> decide
  source_destination := by cases p <;> decide
  scratch_destination := by cases p <;> decide
  scan := .copy f p
  restore := .restore f p
  after := some (match p with | .header => .copy f .demands | _ => .send f p)
  initial := idle C B
  record := fun x => (x,C.init,B.init,D.initialState)
  read := Prod.fst
  read_record _ := rfl

def send (f : Bool) (p : Part) :=
  move C B (a 4) (match p with | .demands => b 0 | _ => b 3) (by cases p <;> decide)
    (.send f p) (match p with
      | .pending => .copy f .kept
      | .kept => .copy f .header
      | _ => .reach f B.entry)

def program : Label C B → Code C B
  | .sort l => StackIndexEmbedding.statement c ((sortTag C B).returningStatement .header (C.code l))
  | .header => (readHeader C B).code
  | .next => peek (c 0) (fun _ x => (x,C.init,B.init,D.initialState)) <|
      branch (fun r => r.1.isSome) (load (fun _ => idle C B) (goto fun _ => .source))
        (load (fun _ => idle C B) halt)
  | .source => (readSource C B).code
  | .target => (readTarget C B).code
  | .copy f p => (copy C B f p).scanCode
  | .restore f p => (copy C B f p).restorePart.code
  | .send f p => (send C B f p).code
  | .reach f l => StackIndexEmbedding.statement b ((batchTag C B f).returningStatement (.wipe f) (B.code l))
  | .wipe f => pop (b 3) (fun _ x => (x,C.init,B.init,D.initialState)) <|
      branch (fun r => r.1.isSome) (load (fun _ => idle C B) (goto fun _ => .wipe f))
        (load (fun _ => idle C B) (goto fun _ => .reverseBits f))
  | .reverseBits f => (reverseBits C B f).code
  | .deliver f => (deliver C B f).code
  | .compare l => StackIndexEmbedding.statement d ((decisionTag C B).returningStatement .commit (D.m l))
  | .commit => (commit C B).code

abbrev controller : FinTM2 where
  K := Port
  k₀ := c 5
  k₁ := a 2
  Γ _ := Symbol
  Λ := Label C B
  σ := Reg C B
  main := .sort C.entry
  initialState := idle C B
  m := program C B

def cfg (l : Option (Label C B)) (f : Frame) : (controller C B).Cfg :=
  ⟨l,idle C B,tapes f⟩
abbrev Run (l : Label C B) (f : Frame) (l' : Option (Label C B)) (f' : Frame) (k : ℕ) :=
  EvalsToInTime (controller C B).step (cfg C B (some l) f) (some (cfg C B l' f')) k

variable {C B}
def chain {l j : Label C B} {r : Option (Label C B)} {x y z : Frame} {s t : ℕ}
    (left : Run C B l x (some j) y s) (right : Run C B j y r z t) : Run C B l x r z (s+t) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

end OnlineReachabilityPreservers.OfflineController
