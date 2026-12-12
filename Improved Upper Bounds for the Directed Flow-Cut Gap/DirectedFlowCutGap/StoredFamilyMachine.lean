import DirectedFlowCutGap.StoredFamilyTrace
import DirectedFlowCutGap.AddressedGuardedRun
import DirectedFlowCutGap.PhysicalCoverExecution

/-! Realize the list lookup on binary references. Include the final halt
attempt, retain the input tape verbatim and bound the appended heap. -/
namespace DirectedFlowCutGap.StoredFamilyMachine
open ImmutableReferenceSimulation ImmutableReferenceTerminal BinaryArithmetic
open BooleanTableRead (BoolList)
open BinaryPredecessorProgram (state)
open StoredFamilyProgram (Spine program)
open StoredFamilyTrace (budget space access)

variable {H B cap p : ℕ} {w : Bits} {xs : List ℕ}

def Loaded (s : BitState 64) (w : Bits) (xs : List ℕ) : Prop :=
  s.pc = 48 ∧ s.stack = [] ∧ value s.next = s.heap.length ∧
  BoolList (eraseState s).heap (eraseState s).registers.a w ∧
  Spine (eraseState s).heap (eraseState s).registers.b xs

def ResultAt (s out : BitState 64) (p limit : ℕ) : Prop :=
  (eraseState out).registers.d = p ∧ out.source = s.source ∧ out.stack = [] ∧ out.pc = 63 ∧
  value out.next = out.heap.length ∧
  ∃ ext : NaturalHeap, (eraseState out).heap = (eraseState s).heap ++ ext ∧ ext.length ≤ limit

theorem terminal {s : BitState 64} (bounded : s.Bounded H B) (ready : Loaded s w xs)
    (within : xs[value w]? = some p) (width : w.length ≤ cap) :
    ∃ t q out, t ≤ budget (value w+1) cap ∧ Run program t q s [] out ∧
      (attempt program out).result = none ∧
      q + (attempt program out).operations ≤ completeBound 64 H B (budget (value w+1) cap) ∧
      ResultAt s out p (space (value w+1) cap) := by
  obtain ⟨pc,empty,dense,input,spine⟩ := ready
  let i := eraseState s
  have start : state i.heap i.heap.length i.registers.a i.registers.b i.registers.c
      i.registers.d [] s.source 48 = eraseState s := by
    cases s
    simp_all [i,eraseState,State.map,state]
  obtain ⟨t,ext,u,v,paid,size,run⟩ := access input spine within width i.registers.c i.registers.d s.source
  rw [start] at run
  have stop : tickNatural program (state (i.heap++ext) (i.heap++ext).length u v
      i.registers.c p [] s.source 63) = none := by rfl
  obtain ⟨q,out,r,eq,halt,bound,tape⟩ := terminating_simulation bounded run stop
  refine ⟨t,q,out,paid,r,halt,bound.trans (SupportSearchEncoding.complete_mono _ _ _ _ _ paid),
    ?_,tape,?_,?_,?_,ext,?_,size⟩
  · rw [eq]; rfl
  · have h : (eraseState out).stack = [] := by rw [eq]; rfl
    simpa [eraseState,State.map] using h
  · have h : (eraseState out).pc = 63 := by rw [eq]; rfl
    exact h
  · have h : (eraseState out).next = (eraseState out).heap.length := by rw [eq]; rfl
    simpa [eraseState,State.map] using h
  · rw [eq]; rfl

def execute (count cap : ℕ) (s : BitState 64) :=
  PhysicalCoverExecution.executeCached program (budget count cap + 1) s 0

theorem realize {s : BitState 64} (bounded : s.Bounded H B) (ready : Loaded s w xs)
    (within : xs[value w]? = some p) (width : w.length ≤ cap) :
    ∃ out fee, execute xs.length cap s = some (out,fee) ∧
      ResultAt s out p (space xs.length cap) ∧
      fee ≤ completeBound 64 H B (budget xs.length cap) := by
  have fits : value w + 1 ≤ xs.length := List.getElem?_eq_some_iff.mp within |>.choose
  obtain ⟨t,q,out,paid,r,halt,bound,ans,tape,stack,pc,dense,ext,h,len⟩ :=
    terminal bounded ready within width
  have cost : budget (value w+1) cap ≤ budget xs.length cap := Nat.mul_le_mul_right _ fits
  refine ⟨out,q+(attempt program out).operations,?_,⟨ans,tape,stack,pc,dense,ext,h,
    len.trans (Nat.mul_le_mul_right _ fits)⟩,
    bound.trans (SupportSearchEncoding.complete_mono _ _ _ _ _ cost)⟩
  rw [execute,PhysicalCoverExecution.executeCached_eq,
    PhysicalCoverExecution.execute_eq r halt _ _ (Nat.lt_succ_of_le (paid.trans cost)),Nat.zero_add]

end DirectedFlowCutGap.StoredFamilyMachine
