import DirectedFlowCutGap.PathCostMaterialization
import DirectedFlowCutGap.SelfDelimitedWordProgram

/-! Serialize the dimension, raw outcome tag, and unframed words of a
solver result. Only stored flags and pointers are used. The tape is
never requested, even when the final word is empty. -/
namespace DirectedFlowCutGap.PairedFrameMachine
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open BooleanTableRead (BoolList)
open PathCostMaterialization (WordList list_extend)
open SelfDelimitedWordProgram (encode)

def program : Program 25 := fun p => match p.val with
  | 0 => .make .r2 (.flag true) 1
  | 1 => .make .r3 (.flag false) 2
  | 2 => .field .r0 .r1 false 3
  | 3 => .call 13 4 .r0
  | 4 => .field .r1 .r1 true 5
  | 5 => .field .r0 .r1 false 6
  | 6 => .call 20 7 .r0
  | 7 => .field .r1 .r1 true 8
  | 8 => .branch .r1 12 12 12 9
  | 9 => .field .r0 .r1 false 10
  | 10 => .call 13 11 .r0
  | 11 => .field .r1 .r1 true 8
  | 12 => .halt
  | 13 => .branch .r0 18 12 12 14
  | 14 => .emit .r2 15
  | 15 => .field .r1 .r0 false 16
  | 16 => .emit .r1 17
  | 17 => .field .r0 .r0 true 13
  | 18 => .emit .r3 19
  | 19 => .ret .r3
  | 20 => .branch .r0 24 12 12 21
  | 21 => .field .r1 .r0 false 22
  | 22 => .emit .r1 23
  | 23 => .field .r0 .r0 true 20
  | _ => .ret .r3

def st (h : NaturalHeap) (tape : Bits) (a b c d : ℕ) (pc : Fin 25)
    (stack : List (Frame ℕ 25) := []) : NaturalState 25 :=
  ⟨h,h.length,⟨a,b,c,d⟩,stack,pc,tape⟩

variable {h : NaturalHeap} {c d root : ℕ} {x : Bits} {tape : Bits}
    {t : ℕ} {events : List Event} {out : NaturalState 25}

theorem marked (stored : BoolList h root x) (yes : h[c]? = some (.flag true))
    (no : h[d]? = some (.flag false)) (a b tmp : ℕ) (ret : Fin 25)
    (tail : NaturalRun program t (st h tape d b c d ret) events out) :
    NaturalRun program (t+5*x.length+3)
      (st h tape root tmp c d 13 [⟨ret,.r0,⟨a,b,c,d⟩⟩])
      ((encode x).map Event.emit ++ events) out := by
  let stack : List (Frame ℕ 25) := [⟨ret,.r0,⟨a,b,c,d⟩⟩]
  induction stored generalizing tmp with
  | @nil p hp =>
    have s0 : tickNatural program (st h tape p tmp c d 13 stack) =
        some ⟨st h tape p tmp c d 18 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hp,tagBranch]
    have s1 : tickNatural program (st h tape p tmp c d 18 stack) =
        some ⟨st h tape p tmp c d 19 stack,[.emit false],0⟩ := by
      simp [tickNatural,program,st,Registers.get,no]
    have s2 : tickNatural program (st h tape p tmp c d 19 stack) =
        some ⟨st h tape d b c d ret,[],0⟩ := rfl
    simpa [stack,encode,Nat.add_assoc] using NaturalRun.step s0 (.step s1 (.step s2 tail))
  | @cons p flag next bit rest hp hf _ ih =>
    have s0 : tickNatural program (st h tape p tmp c d 13 stack) =
        some ⟨st h tape p tmp c d 14 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hp,tagBranch]
    have s1 : tickNatural program (st h tape p tmp c d 14 stack) =
        some ⟨st h tape p tmp c d 15 stack,[.emit true],0⟩ := by
      simp [tickNatural,program,st,Registers.get,yes]
    have s2 : tickNatural program (st h tape p tmp c d 15 stack) =
        some ⟨st h tape p flag c d 16 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,Registers.set,hp]
    have s3 : tickNatural program (st h tape p flag c d 16 stack) =
        some ⟨st h tape p flag c d 17 stack,[.emit bit],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hf]
    have s4 : tickNatural program (st h tape p flag c d 17 stack) =
        some ⟨st h tape next flag c d 13 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,Registers.set,hp]
    simpa [stack,encode,Nat.mul_add,Nat.add_assoc] using
      NaturalRun.step s0 (.step s1 (.step s2 (.step s3 (.step s4 (ih flag)))))

theorem raw (stored : BoolList h root x) (a b tmp : ℕ) (ret : Fin 25)
    (tail : NaturalRun program t (st h tape d b c d ret) events out) :
    NaturalRun program (t+4*x.length+2)
      (st h tape root tmp c d 20 [⟨ret,.r0,⟨a,b,c,d⟩⟩])
      (x.map Event.emit ++ events) out := by
  let stack : List (Frame ℕ 25) := [⟨ret,.r0,⟨a,b,c,d⟩⟩]
  induction stored generalizing tmp with
  | @nil p hp =>
    have s0 : tickNatural program (st h tape p tmp c d 20 stack) =
        some ⟨st h tape p tmp c d 24 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hp,tagBranch]
    have s2 : tickNatural program (st h tape p tmp c d 24 stack) =
        some ⟨st h tape d b c d ret,[],0⟩ := rfl
    simpa [stack,Nat.add_assoc] using NaturalRun.step s0 (.step s2 tail)
  | @cons p flag next bit rest hp hf _ ih =>
    have s0 : tickNatural program (st h tape p tmp c d 20 stack) =
        some ⟨st h tape p tmp c d 21 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hp,tagBranch]
    have s2 : tickNatural program (st h tape p tmp c d 21 stack) =
        some ⟨st h tape p flag c d 22 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,Registers.set,hp]
    have s3 : tickNatural program (st h tape p flag c d 22 stack) =
        some ⟨st h tape p flag c d 23 stack,[.emit bit],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hf]
    have s4 : tickNatural program (st h tape p flag c d 23 stack) =
        some ⟨st h tape next flag c d 20 stack,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,Registers.set,hp]
    simpa [stack,Nat.mul_add,Nat.add_assoc] using
      NaturalRun.step s0 (.step s2 (.step s3 (.step s4 (ih flag))))

def body (xs : List Bits) := xs.flatMap encode

def cost : List Bits → ℕ
  | [] => 1
  | x :: xs => cost xs + 5*x.length + 7

theorem rows {xs : List Bits} (stored : WordList h root xs)
    (yes : h[c]? = some (.flag true)) (no : h[d]? = some (.flag false)) (a : ℕ) (src : Bits) :
    ∃ u v, NaturalRun program (cost xs) (st h src a root c d 8) ((body xs).map Event.emit)
      (st h src u v c d 12) := by
  induction stored generalizing a with
  | @nil p hp =>
    have endStep : tickNatural program (st h src a p c d 8) =
        some ⟨st h src a p c d 12,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hp,tagBranch]
    exact ⟨a,p,NaturalRun.step endStep (.done _)⟩
  | @cons p head rest x xs hp rep _ ih =>
    obtain ⟨u,v,run⟩ := ih d
    have s0 : tickNatural program (st h src a p c d 8) =
        some ⟨st h src a p c d 9,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,hp,tagBranch]
    have s1 : tickNatural program (st h src a p c d 9) =
        some ⟨st h src head p c d 10,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,Registers.set,hp]
    have s2 : tickNatural program (st h src head p c d 10) =
        some ⟨st h src head p c d 13 [⟨11,.r0,⟨head,p,c,d⟩⟩],[],0⟩ := rfl
    have s3 : tickNatural program (st h src d p c d 11) =
        some ⟨st h src d rest c d 8,[],0⟩ := by
      simp [tickNatural,program,st,Registers.get,Registers.set,hp]
    have call := marked rep yes no head p p 11 (.step s3 run)
    refine ⟨u,v,?_⟩
    rw [cost, show cost xs + 5*x.length + 7 = cost xs + 1 + 5*x.length + 3 + 1 + 1 + 1 by omega]
    simpa only [body,List.flatMap_cons,List.map_append,List.nil_append] using
      NaturalRun.step s0 (.step s1 (.step s2 call))

def frame (dim tag : Bits) (xs : List Bits) := encode dim ++ tag ++ body xs

def steps (dim tag : Bits) (xs : List Bits) := cost xs + 4*tag.length + 5*dim.length + 13

theorem payload {dim tag : Bits} {xs : List Bits}
    (input : WordList h root (dim :: tag :: xs))
    (yes : h[c]? = some (.flag true)) (no : h[d]? = some (.flag false)) (a : ℕ) (src : Bits) :
    ∃ u v, NaturalRun program (cost xs + 4*tag.length + 5*dim.length + 11)
      (st h src a root c d 2) ((frame dim tag xs).map Event.emit) (st h src u v c d 12) := by
  cases input with
  | @cons _ header rest _ _ hp hdr tail =>
    cases tail with
    | @cons _ code start _ _ ht rawTag table =>
      obtain ⟨u,v,r⟩ := rows table yes no d src
      have s7 : tickNatural program (st h src d rest c d 7) =
          some ⟨st h src d start c d 8,[],0⟩ := by
        simp [tickNatural,program,st,Registers.get,Registers.set,ht]
      have s6 : tickNatural program (st h src code rest c d 6) =
          some ⟨st h src code rest c d 20 [⟨7,.r0,⟨code,rest,c,d⟩⟩],[],0⟩ := rfl
      have s5 : tickNatural program (st h src d rest c d 5) =
          some ⟨st h src code rest c d 6,[],0⟩ := by
        simp [tickNatural,program,st,Registers.get,Registers.set,ht]
      have s4 : tickNatural program (st h src d root c d 4) =
          some ⟨st h src d rest c d 5,[],0⟩ := by
        simp [tickNatural,program,st,Registers.get,Registers.set,hp]
      have s3 : tickNatural program (st h src header root c d 3) =
          some ⟨st h src header root c d 13 [⟨4,.r0,⟨header,root,c,d⟩⟩],[],0⟩ := rfl
      have s2 : tickNatural program (st h src a root c d 2) =
          some ⟨st h src header root c d 3,[],0⟩ := by
        simp [tickNatural,program,st,Registers.get,Registers.set,hp]
      have tagged := raw rawTag code rest rest 7 (.step s7 r)
      have written := marked hdr yes no header root root 4 (.step s4 (.step s5 (.step s6 tagged)))
      refine ⟨u,v,?_⟩
      rw [show cost xs + 4*tag.length + 5*dim.length + 11 =
        cost xs + 1 + 4*tag.length + 2 + 1 + 1 + 1 + 5*dim.length + 3 + 1 + 1 by omega]
      simpa only [frame,List.map_append,List.append_assoc,List.nil_append] using
        NaturalRun.step s2 (.step s3 written)

theorem body_bound (xs : List Bits) : cost xs ≤ 7*(body xs).length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [cost,body,List.flatMap_cons,List.length_append,SelfDelimitedWordProgram.encode_length] at *
    omega

theorem step_bound (dim tag : Bits) (xs : List Bits) : steps dim tag xs ≤
    7*(frame dim tag xs).length+7 := by
  have h := body_bound xs
  simp only [steps,frame,List.length_append,SelfDelimitedWordProgram.encode_length]
  omega

theorem trace {dim tag : Bits} {xs : List Bits}
    (input : WordList h root (dim :: tag :: xs)) (a b e : ℕ) (src : Bits) :
    ∃ final, NaturalRun program (steps dim tag xs)
      (st h src a root b e 0) ((frame dim tag xs).map Event.emit) final ∧
      tickNatural program final = none ∧ final.source = src ∧
      final.heap = h ++ [.flag true,.flag false] ∧ final.stack = [] ∧ final.pc = 12 := by
  let aug : NaturalHeap := h ++ [.flag true,.flag false]
  have yes : aug[h.length]? = some (.flag true) := by
    simp [aug]
  have no : aug[h.length+1]? = some (.flag false) := by
    simp [aug]
  obtain ⟨u,v,run⟩ := payload (list_extend input [.flag true,.flag false]) yes no a src
  have s0 : tickNatural program (st h src a root b e 0) =
      some ⟨st (h++[.flag true]) src a root h.length e 1,[],0⟩ := by
    simp [tickNatural,program,st,allocateNatural,Recipe.cell,Registers.set]
  have s1 : tickNatural program (st (h++[.flag true]) src a root h.length e 1) =
      some ⟨st aug src a root h.length (h.length+1) 2,[],0⟩ := by
    simp [tickNatural,program,st,allocateNatural,Recipe.cell,Registers.set,aug,Nat.add_assoc]
  exact ⟨_,NaturalRun.step s0 (.step s1 run),rfl,rfl,rfl,rfl,rfl⟩

theorem bit_run {dim tag : Bits} {xs : List Bits} {H B : ℕ}
    (initial : BitState 25) (bounded : initial.Bounded H B)
    (start : initial.pc = 0) (empty : initial.stack = [])
    (fresh : value initial.next = initial.heap.length)
    (input : WordList (eraseState initial).heap (eraseState initial).registers.b (dim :: tag :: xs)) :
    ∃ q final, Run program (steps dim tag xs) q initial ((frame dim tag xs).map Event.emit) final ∧
      (attempt program final).result = none ∧ final.source = initial.source ∧
      (eraseState final).heap = (eraseState initial).heap ++ [.flag true,.flag false] ∧
      q+(attempt program final).operations ≤ completeBound 25 H B (steps dim tag xs) := by
  let r := (eraseState initial).registers
  have identity : eraseState initial = st (eraseState initial).heap initial.source
      r.a r.b r.c r.d 0 := by
    simp [r,eraseState,State.map,st,start,empty,fresh,Registers.map]
  obtain ⟨final,run,stop,src,heap,_⟩ := trace input r.a r.c r.d initial.source
  rw [← identity] at run
  obtain ⟨q,out,actual,eq,halt,paid,rest⟩ := terminating_simulation bounded run stop
  exact ⟨q,out,actual,halt,rest.trans src,by rw [eq,heap],paid⟩

end DirectedFlowCutGap.PairedFrameMachine
