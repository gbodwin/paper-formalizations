namespace DirectedFlowCutGap.DispatchCore

inductive Register where
  | r0 | r1 | r2 | r3

structure Registers where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Registers.get (registers : Registers) : Register → Nat
  | .r0 => registers.a
  | .r1 => registers.b
  | .r2 => registers.c
  | .r3 => registers.d

def Registers.set (registers : Registers) (destination : Register) (address : Nat) : Registers :=
  match destination with
  | .r0 => {registers with a := address}
  | .r1 => {registers with b := address}
  | .r2 => {registers with c := address}
  | .r3 => {registers with d := address}

inductive Cell where
  | nil
  | flag (value : Bool)
  | pair (left right : Nat)

inductive Recipe where
  | nil
  | flag (value : Bool)
  | pair (left right : Register)

def Recipe.cell (registers : Registers) : Recipe → Cell
  | .nil => .nil
  | .flag bit => .flag bit
  | .pair left right => .pair (registers.get left) (registers.get right)

inductive Instruction (slots : Nat) where
  | move (destination source : Register) (next : Fin slots)
  | make (destination : Register) (recipe : Recipe) (next : Fin slots)
  | branch (source : Register) (nilCase falseCase trueCase pairCase : Fin slots)
  | field (destination source : Register) (right : Bool) (next : Fin slots)
  | call (entry continuation : Fin slots) (destination : Register)
  | ret (source : Register)
  | request (destination : Register) (next : Fin slots)
  | emit (source : Register) (next : Fin slots)
  | halt

inductive Event where
  | request (value : Bool)
  | emit (value : Bool)

structure Frame (slots : Nat) where
  continuation : Fin slots
  destination : Register
  saved : Registers

structure State (slots : Nat) where
  heap : Array Cell
  registers : Registers
  stack : List (Frame slots)
  pc : Fin slots
  source : List Bool

inductive Stop where
  | halt
  | invalid
  | fuel
  deriving DecidableEq

inductive Step (slots : Nat) where
  | finished (reason : Stop) (state : State slots)
  | advanced (state : State slots) (event : Option Event)

def initial {slots : Nat} (pc : Fin slots) (source : List Bool) : State slots :=
  ⟨#[], ⟨0,0,0,0⟩, [], pc, source⟩

def allocate {slots : Nat} (state : State slots) (destination : Register) (cell : Cell)
    (next : Fin slots) (event : Option Event) : Step slots :=
  match state with
  | ⟨heap,registers,stack,_,source⟩ =>
    let address := heap.size
    .advanced ⟨heap.push cell,registers.set destination address,stack,next,source⟩ event

def step {slots : Nat} (program : Fin slots → Instruction slots) (state : State slots) : Step slots :=
  match program state.pc with
  | .halt => .finished .halt state
  | .move destination source next =>
    .advanced {state with registers := state.registers.set destination (state.registers.get source), pc := next} none
  | .make destination recipe next =>
    allocate state destination (recipe.cell state.registers) next none
  | .branch source nilCase falseCase trueCase pairCase =>
    match state.heap[state.registers.get source]? with
    | none => .finished .invalid state
    | some cell =>
      let next := match cell with
        | .nil => nilCase
        | .flag false => falseCase
        | .flag true => trueCase
        | .pair _ _ => pairCase
      .advanced {state with pc := next} none
  | .field destination source right next =>
    match state.heap[state.registers.get source]? with
    | some (.pair a b) =>
      .advanced {state with registers := state.registers.set destination (if right then b else a), pc := next} none
    | _ => .finished .invalid state
  | .call entry continuation destination =>
    let frame : Frame slots := ⟨continuation,destination,state.registers⟩
    .advanced {state with stack := frame::state.stack, pc := entry} none
  | .ret source =>
    match state.stack with
    | [] => .finished .invalid state
    | frame::rest =>
      let registers := frame.saved.set frame.destination (state.registers.get source)
      .advanced {state with registers, stack := rest, pc := frame.continuation} none
  | .request destination next =>
    let bit := state.source.headD false
    allocate {state with source := state.source.tail} destination (.flag bit) next (some (.request bit))
  | .emit source next =>
    match state.heap[state.registers.get source]? with
    | some (.flag bit) => .advanced {state with pc := next} (some (.emit bit))
    | _ => .finished .invalid state

structure Run (slots : Nat) where
  state : State slots
  reason : Stop
  eventsReversed : List Event
  ticks : Nat

def drive {slots : Nat} (program : Fin slots → Instruction slots) :
    Nat → State slots → List Event → Nat → Run slots
  | 0,state,events,ticks => ⟨state,.fuel,events,ticks⟩
  | fuel+1,state,events,ticks =>
    match step program state with
    | .finished reason state => ⟨state,reason,events,ticks⟩
    | .advanced state emitted =>
      let events := match emitted with
        | some event => event::events
        | none => events
      drive program fuel state events (ticks+1)

end DirectedFlowCutGap.DispatchCore
