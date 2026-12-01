import DirectedFlowCutGap.DispatchCore
import DirectedFlowCutGap.ImmutableReferenceSimulation

/-! Dense natural-address execution of the fixed dispatch instruction table.
The correspondence below preserves the mathematical heap, the continuation
stack and the literal events. The physical bit-address meter is a separate
part of the reference model. -/
namespace DirectedFlowCutGap.NaturalDispatchRefinement

open ImmutableReferenceSimulation

private def targetRegister : Reg → DispatchCore.Register
  | .r0 => .r0
  | .r1 => .r1
  | .r2 => .r2
  | .r3 => .r3

private def referenceRegister : DispatchCore.Register → Reg
  | .r0 => .r0
  | .r1 => .r1
  | .r2 => .r2
  | .r3 => .r3

private def referenceRegisters (r : DispatchCore.Registers) : Registers ℕ := ⟨r.a,r.b,r.c,r.d⟩

private theorem register_get (r : DispatchCore.Registers) (key : Reg) :
    r.get (targetRegister key) = (referenceRegisters r).get key := by
  cases key <;> rfl

private theorem register_set (r : DispatchCore.Registers) (key : Reg) (address : ℕ) :
    referenceRegisters (r.set (targetRegister key) address) = (referenceRegisters r).set key address := by
  cases key <;> rfl

private theorem register_set_back (r : DispatchCore.Registers) (key : DispatchCore.Register)
    (address : ℕ) :
    referenceRegisters (r.set key address) = (referenceRegisters r).set (referenceRegister key) address := by
  cases key <;> rfl

private theorem register_roundtrip (key : Reg) : referenceRegister (targetRegister key) = key := by
  cases key <;> rfl

private def referenceCell : DispatchCore.Cell → Cell ℕ
  | .nil => .nil
  | .flag bit => .flag bit
  | .pair left right => .pair left right

private def referenceFrame {slots : ℕ} (f : DispatchCore.Frame slots) : Frame ℕ slots :=
  ⟨f.continuation, referenceRegister f.destination, referenceRegisters f.saved⟩

def observation {slots : ℕ} (s : DispatchCore.State slots) : NaturalState slots :=
  ⟨s.heap.toList.map referenceCell, s.heap.size, referenceRegisters s.registers,
    s.stack.map referenceFrame, s.pc, s.source⟩

def referenceEvent : DispatchCore.Event → Event
  | .request bit => .request bit
  | .emit bit => .emit bit

private def resultView {slots : ℕ} : DispatchCore.Step slots → Option (Result ℕ slots)
  | .finished _ _ => none
  | .advanced s event => some ⟨observation s, event.toList.map referenceEvent, 0⟩

private def targetRecipe : Recipe → DispatchCore.Recipe
  | .nil => .nil
  | .flag bit => .flag bit
  | .pair left right => .pair (targetRegister left) (targetRegister right)

private theorem recipe_cell (r : DispatchCore.Registers) (recipe : Recipe) :
    referenceCell ((targetRecipe recipe).cell r) = recipe.cell (referenceRegisters r) := by
  cases recipe <;> simp [targetRecipe, DispatchCore.Recipe.cell, Recipe.cell, referenceCell, register_get]

def encode {slots : ℕ} : Instruction slots → DispatchCore.Instruction slots
  | .halt => .halt
  | .move dst src next => .move (targetRegister dst) (targetRegister src) next
  | .make dst recipe next => .make (targetRegister dst) (targetRecipe recipe) next
  | .branch src onNil onFalse onTrue onPair => .branch (targetRegister src) onNil onFalse onTrue onPair
  | .field dst src right next => .field (targetRegister dst) (targetRegister src) right next
  | .call entry continuation dst => .call entry continuation (targetRegister dst)
  | .ret src => .ret (targetRegister src)
  | .request dst next => .request (targetRegister dst) next
  | .emit src next => .emit (targetRegister src) next

private theorem read_view {slots : ℕ} (s : DispatchCore.State slots) (i : ℕ) :
    (observation s).heap[i]? = (s.heap[i]?).map referenceCell := by
  simp only [observation, List.getElem?_map, Array.getElem?_toList]

private theorem allocate_view {slots : ℕ} (s : DispatchCore.State slots) (dst : Reg) (cell : DispatchCore.Cell)
    (next : Fin slots) (event : Option DispatchCore.Event) :
    resultView (DispatchCore.allocate s (targetRegister dst) cell next event) =
      some (allocateNatural (observation s) dst (referenceCell cell) next (event.toList.map referenceEvent)) := by
  cases s
  simp only [DispatchCore.allocate, resultView, observation, allocateNatural, Array.toList_push,
    List.map_append, List.map_cons, List.map_nil, Array.size_push, register_set]

theorem step_view {slots : ℕ} (p : Program slots) (s : DispatchCore.State slots) :
    resultView (DispatchCore.step (fun pc => encode (p pc)) s) = tickNatural p (observation s) := by
  simp only [DispatchCore.step, tickNatural, show (observation s).pc = s.pc from rfl]
  cases selected : p s.pc with
  | halt => rfl
  | move dst src next =>
    simp only [encode, resultView, observation, register_get, register_set, Option.toList_none, List.map_nil]
  | make dst recipe next =>
    simp only [encode, allocate_view, recipe_cell, Option.toList_none, List.map_nil]
    rfl
  | branch src onNil onFalse onTrue onPair =>
    have stepRead : (observation s).heap[(observation s).registers.get src]? =
        (s.heap[s.registers.get (targetRegister src)]?).map referenceCell := by
      rw [read_view, register_get]
      rfl
    simp only [encode, stepRead]
    cases loaded : s.heap[s.registers.get (targetRegister src)]? with
    | none => rfl
    | some item =>
      cases item with
      | nil => rfl
      | flag value => cases value <;> rfl
      | pair left right => rfl
  | field dst src right next =>
    have stepRead : (observation s).heap[(observation s).registers.get src]? =
        (s.heap[s.registers.get (targetRegister src)]?).map referenceCell := by
      rw [read_view, register_get]
      rfl
    simp only [encode, stepRead]
    cases loaded : s.heap[s.registers.get (targetRegister src)]? with
    | none => rfl
    | some item =>
      cases item with
      | nil => rfl
      | flag value => rfl
      | pair left right =>
        simp only [Option.map_some, referenceCell, resultView, observation, register_set,
          Option.toList_none, List.map_nil]
  | call entry continuation dst =>
    simp only [encode, resultView, observation, List.map_cons, referenceFrame, register_roundtrip,
      Option.toList_none, List.map_nil]
  | ret src =>
    simp only [encode, show (observation s).stack = s.stack.map referenceFrame from rfl]
    cases stopped : s.stack with
    | nil => rfl
    | cons top rest =>
      simp only [List.map_cons, resultView, observation, referenceFrame, register_get, register_set_back,
        Option.toList_none, List.map_nil]
  | request dst next =>
    simp only [encode, allocate_view]
    rfl
  | emit src next =>
    have stepRead : (observation s).heap[(observation s).registers.get src]? =
        (s.heap[s.registers.get (targetRegister src)]?).map referenceCell := by
      rw [read_view, register_get]
      rfl
    simp only [encode, stepRead]
    cases loaded : s.heap[s.registers.get (targetRegister src)]? with
    | none => rfl
    | some item => cases item <;> rfl

private theorem drive_after_step {slots : ℕ} {p : Fin slots → DispatchCore.Instruction slots}
    {start next : DispatchCore.State slots} {event : Option DispatchCore.Event}
    (transition : DispatchCore.step p start = .advanced next event)
    (fuel elapsed : ℕ) (previous : List DispatchCore.Event) :
    DispatchCore.drive p (fuel+1) start previous elapsed =
      DispatchCore.drive p fuel next (event.toList ++ previous) (elapsed+1) := by
  rw [DispatchCore.drive, transition]
  cases event <;> rfl

theorem drive_view {slots ticks : ℕ} {p : Program slots} {start final : NaturalState slots}
    {events : List Event} (trace : NaturalRun p ticks start events final) :
    p final.pc = .halt →
    ∀ (initial : DispatchCore.State slots), observation initial = start →
    ∀ (previous : List DispatchCore.Event) (elapsed extra : ℕ),
      let out := DispatchCore.drive (fun pc => encode (p pc)) (ticks+extra+1) initial previous elapsed
      observation out.state = final ∧ out.reason = .halt ∧ out.ticks = elapsed+ticks ∧
        out.eventsReversed.map referenceEvent = events.reverse ++ previous.map referenceEvent := by
  induction trace with
  | done s =>
    intro stops initial related previous elapsed extra
    have halted : p initial.pc = .halt := by
      change p (observation initial).pc = .halt
      rw [related]
      exact stops
    have transition : DispatchCore.step (fun pc => encode (p pc)) initial = .finished .halt initial := by
      simp only [DispatchCore.step, halted, encode]
    simp only [DispatchCore.drive, transition, related, Nat.add_zero,
      List.reverse_nil, List.nil_append, and_self]
  | @step s final result ticks events first rest ih =>
    intro stops initial related previous elapsed extra
    have agreement := step_view p initial
    rw [related, first] at agreement
    cases transitioned : DispatchCore.step (fun pc => encode (p pc)) initial with
    | finished reason state =>
      simp only [transitioned, resultView, reduceCtorEq] at agreement
    | advanced next event =>
      have exactStep :
          (⟨observation next, event.toList.map referenceEvent, 0⟩ : Result ℕ slots) = result := by
        apply Option.some.inj
        simpa only [transitioned, resultView] using agreement
      let updated := event.toList ++ previous
      have stateExact : observation next = result.state := congrArg Result.state exactStep
      have emitted : event.toList.map referenceEvent = result.events := congrArg Result.events exactStep
      have once : result.events.reverse = result.events := by
        rw [← emitted]
        cases event <;> rfl
      have fuel : ticks+1+extra+1 = (ticks+extra+1)+1 := by omega
      rw [fuel, drive_after_step transitioned]
      obtain ⟨matched, halt, count, emittedTail⟩ := ih stops next stateExact updated (elapsed+1) extra
      refine ⟨matched, halt, count.trans (by omega), ?_⟩
      simpa only [updated, List.map_append, emitted, List.reverse_append, once, List.append_assoc] using emittedTail

theorem accepts_trace {slots : ℕ} (p : Program slots) (limit : ℕ)
    (initial : DispatchCore.State slots) (requests : List Bool)
    (accept : NaturalState slots → Prop)
    (termination : ∃ (ticks : ℕ) (final : NaturalState slots), ticks ≤ limit ∧
      NaturalRun p ticks (observation initial) (requests.map Event.request) final ∧
      p final.pc = .halt ∧ final.source = [] ∧ accept final) :
    let out := DispatchCore.drive (fun pc => encode (p pc)) (limit+1) initial [] 0
    out.reason = .halt ∧ out.state.source = [] ∧ out.ticks ≤ limit ∧
      out.eventsReversed.reverse.map referenceEvent = requests.map Event.request ∧
        accept (observation out.state) := by
  obtain ⟨ticks, final, bound, trace, halted, empty, outputs⟩ := termination
  have fuel : ticks+(limit-ticks)+1 = limit+1 :=
    congrArg (fun x : ℕ => x+1) (Nat.add_sub_of_le bound)
  have checked := drive_view trace halted initial rfl [] 0 (limit-ticks)
  rw [fuel] at checked
  let out := DispatchCore.drive (fun pc => encode (p pc)) (limit+1) initial [] 0
  change observation out.state = final ∧ _ at checked
  obtain ⟨matched, stops, count, events⟩ := checked
  have unread : out.state.source = [] := (congrArg State.source matched).trans empty
  have stayed : out.eventsReversed.reverse.map referenceEvent = requests.map Event.request := by
    have ordered := congrArg List.reverse events
    simpa only [List.map_nil, List.append_nil, List.reverse_reverse, List.map_reverse] using ordered
  have tickEqual : out.ticks = ticks := by simpa only [Nat.zero_add] using count
  exact ⟨stops, unread, tickEqual.trans_le bound, stayed, matched.symm ▸ outputs⟩

end DirectedFlowCutGap.NaturalDispatchRefinement
