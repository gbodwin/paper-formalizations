import DirectedFlowCutGap.StoredCountProgram
import DirectedFlowCutGap.StoredFamilyPolynomial

/-! Exact instruction trace for both counts, with the same list heap
retained throughout. The input may be empty. -/
namespace DirectedFlowCutGap.StoredCountTrace
open ImmutableReferenceSimulation BinaryArithmetic
open BooleanTableRead (BoolList)
open BinarySizeProgram (state)
open StoredCountProgram (program count_call fuel_call join)
open StoredCountCost (instructions records)
open StoredFamilyProgram (Spine)

theorem trace {h : NaturalHeap} {a : ℕ} {xs : List ℕ} (input : Spine h a xs)
    (b c d : ℕ) (source : Bits) :
    ∃ ext p q, ext.length = records xs.length ∧
      NaturalRun program (instructions xs.length) (state h h.length a b c d [] source 42) []
        (state (h++ext) (h++ext).length p p c q [] source 45) ∧
      BoolList (h++ext) p xs.length.bits ∧ BoolList (h++ext) q xs.length.size.bits := by
  obtain ⟨u,p,len,first,bound⟩ := count_call input b c d source
  obtain ⟨v,q,cells,last,fuel⟩ := fuel_call bound c d source
  have start : tickNatural program (state h h.length a b c d [] source 42) =
      some ⟨state h h.length a b c d [⟨43,.r1,⟨a,b,c,d⟩⟩] source 29,[],0⟩ := by rfl
  have point : tickNatural program (state (h++u) (h++u).length a p c d [] source 43) =
      some ⟨state (h++u) (h++u).length p p c d [] source 44,[],0⟩ := by rfl
  have call : tickNatural program (state (h++u) (h++u).length p p c d [] source 44) =
      some ⟨state (h++u) (h++u).length p p c d [⟨45,.r3,⟨p,p,c,d⟩⟩] source 29,[],0⟩ := by rfl
  have body := NaturalRun.step start (join first (NaturalRun.step point (NaturalRun.step call last)))
  refine ⟨u++v,p,q,?_,?_,?_,?_⟩
  · rw [List.length_append,len,cells,records]
    omega
  · rw [← List.append_assoc]
    unfold instructions
    convert body using 1 <;> first | omega | rfl
  · rw [← List.append_assoc]
    exact PackedBooleanConstructor.boolList_extend bound v
  · rw [← List.append_assoc]
    exact fuel

def Ready (s : BitState 48) (xs : List ℕ) : Prop :=
  s.pc = 42 ∧ s.stack = [] ∧ value s.next = s.heap.length ∧
  Spine (eraseState s).heap (eraseState s).registers.a xs

structure Answer (s out : BitState 48) (n : ℕ) : Prop where
  bound : BoolList (eraseState out).heap (eraseState out).registers.b n.bits
  fuel : BoolList (eraseState out).heap (eraseState out).registers.d n.size.bits
  tape : out.source = s.source
  quiet : out.stack = []
  halt : out.pc = 45
  dense : value out.next = out.heap.length
  kept : ∃ ext : NaturalHeap, (eraseState out).heap = (eraseState s).heap++ext ∧ ext.length = records n

open ImmutableReferenceTerminal

theorem terminal {H B : ℕ} {s : BitState 48} {xs : List ℕ} (bounded : s.Bounded H B)
    (ready : Ready s xs) :
    ∃ cost out, Run program (instructions xs.length) cost s [] out ∧
      (attempt program out).result = none ∧
      cost+(attempt program out).operations ≤ completeBound 48 H B (instructions xs.length) ∧
      Answer s out xs.length := by
  obtain ⟨pc,quiet,dense,input⟩ := ready
  let i := eraseState s
  have start : state i.heap i.heap.length i.registers.a i.registers.b i.registers.c
      i.registers.d [] s.source 42 = eraseState s := by
    cases s
    simp_all [i,eraseState,State.map,state]
  obtain ⟨ext,p,q,length,run,bound,fuel⟩ := trace input i.registers.b i.registers.c i.registers.d s.source
  rw [start] at run
  have stop : tickNatural program (state (i.heap++ext) (i.heap++ext).length p p
      i.registers.c q [] s.source 45) = none := by rfl
  obtain ⟨cost,out,actual,eq,halt,paid,tape⟩ := terminating_simulation bounded run stop
  refine ⟨cost,out,actual,halt,paid,?_,?_,tape,?_,?_,?_,ext,?_,length⟩
  · rw [eq]; exact bound
  · rw [eq]; exact fuel
  · have h : (eraseState out).stack = [] := by rw [eq]; rfl
    simpa [eraseState,State.map] using h
  · have h : (eraseState out).pc = 45 := by rw [eq]; rfl
    exact h
  · have h : (eraseState out).next = (eraseState out).heap.length := by rw [eq]; rfl
    simpa [eraseState,State.map] using h
  · rw [eq]; rfl

end DirectedFlowCutGap.StoredCountTrace
