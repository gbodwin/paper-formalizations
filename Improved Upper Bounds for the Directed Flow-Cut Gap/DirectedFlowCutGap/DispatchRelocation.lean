import DirectedFlowCutGap.DispatchCore
import Lean.Elab.Tactic.Omega

/-! Register-machine simulation under a change of heap addresses. The small
heap can omit any cells that its registers and saved frames cannot reach. -/
namespace DirectedFlowCutGap.DispatchRelocation

open DispatchCore

def mapRegisters (address : Nat → Nat) (r : Registers) : Registers :=
  ⟨address r.a, address r.b, address r.c, address r.d⟩

def mapCell (address : Nat → Nat) : Cell → Cell
  | .nil => .nil
  | .flag bit => .flag bit
  | .pair a b => .pair (address a) (address b)

def mapFrame {slots : Nat} (address : Nat → Nat) (frame : Frame slots) : Frame slots :=
  {frame with saved := mapRegisters address frame.saved}

def RegisterRange (limit : Nat) (r : Registers) : Prop :=
  ∀ reg : Register, r.get reg < limit

def CellRange (limit : Nat) : Cell → Prop
  | .pair a b => a < limit ∧ b < limit
  | _ => True

structure Renames {slots : Nat} (address : Nat → Nat) (small large : State slots) : Prop where
  registerRange : RegisterRange small.heap.size small.registers
  stackRange : ∀ frame ∈ small.stack, RegisterRange small.heap.size frame.saved
  cellRange : ∀ {i : Nat} {cell : Cell}, small.heap[i]? = some cell → CellRange small.heap.size cell
  registers : mapRegisters address small.registers = large.registers
  stack : small.stack.map (mapFrame address) = large.stack
  pc : small.pc = large.pc
  source : small.source = large.source
  cell : ∀ {i : Nat} {item : Cell}, small.heap[i]? = some item →
    large.heap[address i]? = some (mapCell address item)

@[simp] theorem mapRegisters_get (f : Nat → Nat) (r : Registers) (k : Register) :
    (mapRegisters f r).get k = f (r.get k) := by
  cases k <;> rfl

@[simp] theorem mapRegisters_set (f : Nat → Nat) (r : Registers) (k : Register) (a : Nat) :
    mapRegisters f (r.set k a) = (mapRegisters f r).set k (f a) := by
  cases k <;> rfl

private theorem registerRange_mono {n m : Nat} {r : Registers} (h : RegisterRange n r)
    (within : n ≤ m) : RegisterRange m r := fun k => Nat.lt_of_lt_of_le (h k) within

private theorem registerRange_set {n : Nat} {r : Registers} (h : RegisterRange n r)
    (k : Register) {a : Nat} (inside : a < n) : RegisterRange n (r.set k a) := by
  intro queried
  cases k <;> cases queried <;>
    first | exact inside | exact h Register.r0 | exact h Register.r1 |
      exact h Register.r2 | exact h Register.r3

private theorem cellRange_mono {n m : Nat} {cell : Cell} (h : CellRange n cell)
    (within : n ≤ m) : CellRange m cell := by
  cases cell with
  | nil | flag => trivial
  | pair a b => exact ⟨Nat.lt_of_lt_of_le h.1 within,Nat.lt_of_lt_of_le h.2 within⟩

private theorem mapRegisters_eq {f g : Nat → Nat} {n : Nat} {r : Registers}
    (h : RegisterRange n r) (same : ∀ i < n, f i = g i) :
    mapRegisters f r = mapRegisters g r := by
  cases r
  simp only [mapRegisters, Registers.mk.injEq]
  exact ⟨same _ (h .r0),same _ (h .r1),same _ (h .r2),same _ (h .r3)⟩

private theorem mapCell_eq {f g : Nat → Nat} {n : Nat} {item : Cell}
    (h : CellRange n item) (same : ∀ i < n, f i = g i) :
    mapCell f item = mapCell g item := by
  cases item with
  | nil | flag => rfl
  | pair a b => simp only [mapCell, same a h.1, same b h.2]

private theorem mapFrame_eq {f g : Nat → Nat} {n slots : Nat} {frame : Frame slots}
    (h : RegisterRange n frame.saved) (same : ∀ i < n, f i = g i) :
    mapFrame f frame = mapFrame g frame := by
  simp only [mapFrame, mapRegisters_eq h same]

private theorem mappedRegistersRange {n m : Nat} {f : Nat → Nat} {r : Registers}
    (h : RegisterRange n r) (inside : ∀ i < n, f i < m) :
    RegisterRange m (mapRegisters f r) := by
  intro k
  rw [mapRegisters_get]
  exact inside _ (h k)

private theorem lookup_some {heap : Array Cell} {i : Nat} (inside : i < heap.size) :
    ∃ cell, heap[i]? = some cell := by
  refine ⟨heap[i]'inside, Array.getElem?_eq_getElem inside⟩

private theorem lookup_inside {heap : Array Cell} {i : Nat} {cell : Cell}
    (found : heap[i]? = some cell) : i < heap.size :=
  (Array.getElem?_eq_some_iff.mp found).choose

theorem mappedAddress_inside {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) {i : Nat} (inside : i < small.heap.size) :
    f i < large.heap.size := by
  obtain ⟨_,found⟩ := lookup_some inside
  exact lookup_inside (h.cell found)

private theorem mapRegisters_comp (f g : Nat → Nat) (r : Registers) :
    mapRegisters g (mapRegisters f r) = mapRegisters (g ∘ f) r := rfl

private theorem mapFrame_comp {slots : Nat} (f g : Nat → Nat) (frame : Frame slots) :
    mapFrame g (mapFrame f frame) = mapFrame (g ∘ f) frame := rfl

private theorem mapCell_comp (f g : Nat → Nat) (cell : Cell) :
    mapCell g (mapCell f cell) = mapCell (g ∘ f) cell := by
  cases cell <;> rfl

theorem Renames.trans {slots : Nat} {f g : Nat → Nat} {s m l : State slots}
    (h : Renames f s m) (j : Renames g m l) : Renames (g ∘ f) s l where
  registerRange := h.registerRange
  stackRange := h.stackRange
  cellRange := h.cellRange
  registers := by
    rw [← mapRegisters_comp, h.registers, j.registers]
  stack := by
    rw [← j.stack, ← h.stack, List.map_map]
    apply List.map_congr_left
    intro frame _
    exact (mapFrame_comp f g frame).symm
  pc := h.pc.trans j.pc
  source := h.source.trans j.source
  cell := by
    intro i item found
    exact (j.cell (h.cell found)).trans (congrArg some (mapCell_comp f g item))

private theorem mapRegisters_id (r : Registers) : mapRegisters id r = r := by
  cases r
  rfl

private theorem mapFrame_id {slots : Nat} (frame : Frame slots) : mapFrame id frame = frame := by
  cases frame
  simp only [mapFrame, mapRegisters_id]

private theorem mapCell_id (item : Cell) : mapCell id item = item := by
  cases item <;> rfl

theorem identity {slots : Nat} (s : State slots)
    (registers : RegisterRange s.heap.size s.registers)
    (frames : ∀ frame ∈ s.stack, RegisterRange s.heap.size frame.saved)
    (cells : ∀ {i : Nat} {cell : Cell}, s.heap[i]? = some cell → CellRange s.heap.size cell) :
    Renames id s s where
  registerRange := registers
  stackRange := frames
  cellRange := cells
  registers := mapRegisters_id _
  stack := by
    calc
      _ = s.stack.map id := List.map_congr_left fun frame _ => mapFrame_id frame
      _ = _ := List.map_id _
  pc := rfl
  source := rfl
  cell := by
    intro i item found
    simpa only [id_eq, mapCell_id] using found

private def allocState {slots : Nat} (s : State slots) (dst : Register) (item : Cell)
    (next : Fin slots) : State slots :=
  {s with heap := s.heap.push item, registers := s.registers.set dst s.heap.size, pc := next}

private theorem allocate_at {slots : Nat} (s : State slots) (dst : Register) (item : Cell)
    (next : Fin slots) (event : Option Event) :
    allocate s dst item next event = .advanced (allocState s dst item next) event := by
  cases s
  rfl

private theorem Renames.extend {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) {item : Cell} (within : CellRange small.heap.size item)
    (dst : Register) (next : Fin slots) :
    ∃ g, Renames g (allocState small dst item next) (allocState large dst (mapCell f item) next) := by
  let g (i : Nat) := if i = small.heap.size then large.heap.size else f i
  have gs : g small.heap.size = large.heap.size := ite_eq_left rfl
  have agreed : ∀ i < small.heap.size, g i = f i := fun i hi => ite_eq_right (Nat.ne_of_lt hi)
  have wider : small.heap.size ≤ (small.heap.push item).size := by
    rw [Array.size_push]
    exact Nat.le_succ _
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, rfl, h.source, ?_⟩
  · apply registerRange_set (registerRange_mono h.registerRange wider)
    rw [Array.size_push]
    exact Nat.lt_succ_self _
  · intro frame member
    exact registerRange_mono (h.stackRange frame member) wider
  · intro i c found
    change (small.heap.push item)[i]? = some c at found
    rw [Array.getElem?_push] at found
    by_cases last : i = small.heap.size
    · rw [ite_eq_left last] at found
      have same := Option.some.inj found
      subst c
      exact cellRange_mono within wider
    · rw [ite_eq_right last] at found
      exact cellRange_mono (h.cellRange found) wider
  · simp only [allocState, mapRegisters_set, mapRegisters_eq h.registerRange agreed, h.registers, gs]
  · change small.stack.map (mapFrame g) = large.stack
    rw [← h.stack]
    apply List.map_congr_left
    intro frame member
    exact mapFrame_eq (h.stackRange frame member) agreed
  · intro i c found
    change (small.heap.push item)[i]? = some c at found
    change (large.heap.push (mapCell f item))[g i]? = some (mapCell g c)
    rw [Array.getElem?_push] at found ⊢
    by_cases last : i = small.heap.size
    · subst i
      rw [ite_eq_left rfl] at found
      have same := Option.some.inj found
      subst c
      rw [gs, ite_eq_left rfl, mapCell_eq within agreed]
    · rw [ite_eq_right last] at found
      have hi := lookup_inside found
      rw [agreed i hi, ite_eq_right (Nat.ne_of_lt (mappedAddress_inside h hi))]
      rw [mapCell_eq (h.cellRange found) agreed]
      exact h.cell found

private theorem Renames.setPC {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (pc : Fin slots) :
    Renames f {small with pc} {large with pc} :=
  ⟨h.registerRange,h.stackRange,h.cellRange,h.registers,h.stack,rfl,h.source,h.cell⟩

private theorem Renames.setRegister {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (dst : Register) {i : Nat} (inside : i < small.heap.size)
    (pc : Fin slots) :
    Renames f {small with registers := small.registers.set dst i, pc}
      {large with registers := large.registers.set dst (f i), pc} :=
  ⟨registerRange_set h.registerRange dst inside,h.stackRange,h.cellRange,
    by simp only [mapRegisters_set, h.registers],h.stack,rfl,h.source,h.cell⟩

private theorem Renames.call {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (entry continuation : Fin slots) (dst : Register) :
    Renames f {small with stack := ⟨continuation,dst,small.registers⟩ :: small.stack, pc := entry}
      {large with stack := ⟨continuation,dst,large.registers⟩ :: large.stack, pc := entry} where
  registerRange := h.registerRange
  stackRange := by
    intro frame member
    change frame ∈ (⟨continuation,dst,small.registers⟩ : Frame slots) :: small.stack at member
    rcases List.mem_cons.mp member with equal | rest
    · subst frame
      exact h.registerRange
    · exact h.stackRange frame rest
  cellRange := h.cellRange
  registers := h.registers
  stack := by
    simp only [List.map_cons, mapFrame, h.registers, h.stack]
  pc := rfl
  source := h.source
  cell := h.cell

private theorem Renames.ret {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (src : Register) {frame : Frame slots} {rest : List (Frame slots)}
    (previous : small.stack = frame :: rest) :
    Renames f
      {small with
        stack := rest
        pc := frame.continuation
        registers := frame.saved.set frame.destination (small.registers.get src)}
      {large with
        stack := rest.map (mapFrame f)
        pc := frame.continuation
        registers := (mapRegisters f frame.saved).set frame.destination (large.registers.get src)} where
  registerRange := registerRange_set (h.stackRange frame
    (by rw [previous]; exact List.mem_cons_self)) frame.destination (h.registerRange src)
  stackRange := fun item member => h.stackRange item (by
    rw [previous]; exact List.mem_cons_of_mem frame member)
  cellRange := h.cellRange
  registers := by simp only [mapRegisters_set, ← mapRegisters_get f small.registers src, h.registers]
  stack := rfl
  pc := rfl
  source := h.source
  cell := h.cell

def Matches {slots : Nat} : Step slots → Step slots → Prop
  | .finished a s, .finished b t => a = b ∧ ∃ f, Renames f s t
  | .advanced s x, .advanced t y => x = y ∧ ∃ f, Renames f s t
  | _, _ => False

private theorem Renames.read {slots : Nat} {f : Nat → Nat} {small large : State slots}
    (h : Renames f small large) (src : Register) :
    ∃ c, small.heap[small.registers.get src]? = some c ∧
      large.heap[large.registers.get src]? = some (mapCell f c) := by
  obtain ⟨c,localRead⟩ := lookup_some (h.registerRange src)
  refine ⟨c,localRead,?_⟩
  rw [← h.registers, mapRegisters_get]
  exact h.cell localRead

theorem step_matches {slots : Nat} (program : Fin slots → Instruction slots)
    {f : Nat → Nat} {small large : State slots} (h : Renames f small large) :
    Matches (step program small) (step program large) := by
  simp only [step, ← h.pc]
  cases chosen : program small.pc with
  | halt => exact ⟨rfl,f,h⟩
  | move dst src next =>
    have read : f (small.registers.get src) = large.registers.get src := by
      rw [← h.registers, mapRegisters_get]
    have update := h.setRegister dst (h.registerRange src) next
    rw [read] at update
    exact ⟨rfl,f,update⟩
  | make dst recipe next =>
    have range : CellRange small.heap.size (recipe.cell small.registers) := by
      cases recipe with
      | nil | flag => trivial
      | pair a b => exact ⟨h.registerRange a,h.registerRange b⟩
    have cell : mapCell f (recipe.cell small.registers) = recipe.cell large.registers := by
      rw [← h.registers]
      cases recipe with
      | nil | flag => rfl
      | pair => simp only [Recipe.cell, mapCell, mapRegisters_get]
    simp only [allocate_at, Matches]
    refine ⟨True.intro,?_⟩
    rw [← cell]
    exact h.extend range dst next
  | branch src a b c d =>
    obtain ⟨item,here,there⟩ := h.read src
    simp only [here,there]
    cases item with
    | nil => exact ⟨rfl,f,h.setPC a⟩
    | flag bit =>
      cases bit
      · exact ⟨rfl,f,h.setPC b⟩
      · exact ⟨rfl,f,h.setPC c⟩
    | pair left right => exact ⟨rfl,f,h.setPC d⟩
  | field dst src right next =>
    obtain ⟨item, here, there⟩ := h.read src
    simp only [here,there]
    cases item with
    | nil | flag => exact ⟨rfl,f,h⟩
    | pair a b =>
      have bounds := h.cellRange here
      cases right
      · exact ⟨rfl,f,h.setRegister dst bounds.1 next⟩
      · exact ⟨rfl,f,h.setRegister dst bounds.2 next⟩
  | call entry continuation dst => exact ⟨rfl,f,h.call entry continuation dst⟩
  | ret src =>
    cases saved : small.stack with
    | nil =>
      have other : large.stack = [] := h.stack.symm.trans (by rw [saved]; rfl)
      rw [other]
      exact ⟨rfl,f,h⟩
    | cons top rest =>
      have other : large.stack = mapFrame f top :: rest.map (mapFrame f) :=
        h.stack.symm.trans (by rw [saved]; rfl)
      rw [other]
      exact ⟨rfl,f,h.ret src saved⟩
  | request dst next =>
    let item := Cell.flag (small.source.headD false)
    have tails : Renames f {small with source := small.source.tail}
        {large with source := large.source.tail} :=
      ⟨h.registerRange,h.stackRange,h.cellRange,h.registers,h.stack,h.pc,
        congrArg List.tail h.source,h.cell⟩
    have bit : large.source.headD false = small.source.headD false := by rw [h.source]
    simp only [bit, allocate_at, Matches]
    exact ⟨True.intro,tails.extend (item := item) (by trivial) dst next⟩
  | emit src next =>
    obtain ⟨item, here, there⟩ := h.read src
    simp only [here,there]
    cases item with
    | nil | pair => exact ⟨rfl,f,h⟩
    | flag bit => exact ⟨rfl,f,h.setPC next⟩

end DirectedFlowCutGap.DispatchRelocation
