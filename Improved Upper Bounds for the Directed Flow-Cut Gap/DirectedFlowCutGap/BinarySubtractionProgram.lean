import DirectedFlowCutGap.BinaryDivision
import DirectedFlowCutGap.PackedBooleanConstructor
import DirectedFlowCutGap.ConcreteExpressionProgram

/-! A fixed addressed borrow table for the raw difference word. Each
recursive step consumes one minuend bit. Missing subtrahend bits are
zero, and the raw word has the width of the minuend. -/
namespace DirectedFlowCutGap.BinarySubtractionProgram

open ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryArithmetic BinaryDivision PackedBooleanConstructor

def program : Program 40 := fun pc => match pc.val with
  | 0 => .branch .r0 24 39 39 1
  | 1 => .branch .r1 18 39 39 2
  | 2 => .field .r2 .r0 false 3
  | 3 => .field .r0 .r0 true 4
  | 4 => .field .r3 .r1 false 5
  | 5 => .field .r1 .r1 true 6
  | 6 => .branch .r2 39 7 8 39
  | 7 => .branch .r3 39 26 29 39
  | 8 => .branch .r3 39 28 26 39
  | 9 => .branch .r0 24 39 39 10
  | 10 => .branch .r1 21 39 39 11
  | 11 => .field .r2 .r0 false 12
  | 12 => .field .r0 .r0 true 13
  | 13 => .field .r3 .r1 false 14
  | 14 => .field .r1 .r1 true 15
  | 15 => .branch .r2 39 16 17 39
  | 16 => .branch .r3 39 29 27 39
  | 17 => .branch .r3 39 26 29 39
  | 18 => .field .r2 .r0 false 19
  | 19 => .field .r0 .r0 true 20
  | 20 => .branch .r2 39 26 28 39
  | 21 => .field .r2 .r0 false 22
  | 22 => .field .r0 .r0 true 23
  | 23 => .branch .r2 39 29 26 39
  | 24 => .make .r3 .nil 25
  | 25 => .ret .r3
  | 26 => .call 0 30 .r3
  | 27 => .call 9 30 .r3
  | 28 => .call 0 32 .r3
  | 29 => .call 9 32 .r3
  | 30 => .make .r2 (.flag false) 31
  | 31 => .make .r3 (.pair .r2 .r3) 34
  | 32 => .make .r2 (.flag true) 33
  | 33 => .make .r3 (.pair .r2 .r3) 34
  | 34 => .ret .r3
  | 35 => .call 0 39 .r3
  | 36 => .call 9 39 .r3
  | _ => .halt

def state (heap : NaturalHeap) (next a b c d : ℕ)
    (stack : List (Frame ℕ 40)) (source : Bits) (pc : Fin 40) : NaturalState 40 :=
  ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩

def entry (borrow : Bool) : Fin 40 := if borrow then 9 else 0
def topEntry (borrow : Bool) : Fin 40 := if borrow then 36 else 35
def finishEntry (bit : Bool) : Fin 40 := if bit then 32 else 30

def steps : Bits → Bits → ℕ
  | [], _ => 3
  | _::tail, [] => steps tail []+9
  | _::tail, _::right => steps tail right+12

def cells (word : Bits) : ℕ := 2*word.length+1

theorem steps_bound (left right : Bits) : steps left right+1 ≤ 12*left.length+4 := by
  induction left generalizing right with
  | nil => rfl
  | cons bit tail ih =>
    cases right with
    | nil => have bound := ih []; simp only [steps,List.length_cons]; omega
    | cons digit rest => have bound := ih rest; simp only [steps,List.length_cons]; omega

private def execute : ℕ → NaturalState 40 → Option (NaturalState 40 × List Event)
  | 0,s => some (s,[])
  | steps+1,s => (tickNatural program s).bind fun reached =>
      (execute steps reached.state).map fun tail => (tail.1,reached.events++tail.2)

private theorem execute_sound {n : ℕ} {s out : NaturalState 40} {events : List Event}
    (known : execute n s = some (out,events)) : NaturalRun program n s events out := by
  induction n generalizing s out events with
  | zero =>
      simp only [execute,Option.some.injEq,Prod.mk.injEq] at known
      rcases known with ⟨rfl,rfl⟩
      exact .done _
  | succ n ih =>
      simp only [execute] at known
      cases reached : tickNatural program s with
      | none => simp [reached] at known
      | some step =>
          simp only [reached,Option.bind_some] at known
          cases tail : execute n step.state with
          | none => simp [tail] at known
          | some result =>
              rcases result with ⟨u,ev⟩
              simp only [tail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at known
              rcases known with ⟨rfl,rfl⟩
              exact .step reached (ih tail)

private theorem pairPrefix (borrow x y : Bool) {heap : NaturalHeap}
    (next a b c d hx tx hy ty : ℕ)
    (px : heap[a]? = some (.pair hx tx)) (fx : heap[hx]? = some (.flag x))
    (py : heap[b]? = some (.pair hy ty)) (fy : heap[hy]? = some (.flag y))
    (stack : List (Frame ℕ 40)) (source : Bits) :
    NaturalRun program 9 (state heap next a b c d stack source (entry borrow)) []
      (state heap next tx ty hx hy
        (⟨finishEntry (fullSubtractor x y borrow).1,.r3,⟨tx,ty,hx,hy⟩⟩::stack)
        source (entry (fullSubtractor x y borrow).2)) := by
  let p1 : Fin 40 := if borrow then 10 else 1
  let p2 : Fin 40 := if borrow then 11 else 2
  let p3 : Fin 40 := if borrow then 12 else 3
  let p4 : Fin 40 := if borrow then 13 else 4
  let p5 : Fin 40 := if borrow then 14 else 5
  let p6 : Fin 40 := if borrow then 15 else 6
  let p7 : Fin 40 := if borrow then (if x then 17 else 16) else (if x then 8 else 7)
  let p8 : Fin 40 := if borrow then
    (if x then (if y then 29 else 26) else (if y then 27 else 29)) else
    (if x then (if y then 26 else 28) else (if y then 29 else 26))
  have t0 : tickNatural program (state heap next a b c d stack source (entry borrow)) =
      some ⟨state heap next a b c d stack source p1,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,entry,p1,Registers.get,px,tagBranch]
  have t1 : tickNatural program (state heap next a b c d stack source p1) =
      some ⟨state heap next a b c d stack source p2,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p1,p2,Registers.get,py,tagBranch]
  have t2 : tickNatural program (state heap next a b c d stack source p2) =
      some ⟨state heap next a b hx d stack source p3,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p2,p3,Registers.get,Registers.set,px]
  have t3 : tickNatural program (state heap next a b hx d stack source p3) =
      some ⟨state heap next tx b hx d stack source p4,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p3,p4,Registers.get,Registers.set,px]
  have t4 : tickNatural program (state heap next tx b hx d stack source p4) =
      some ⟨state heap next tx b hx hy stack source p5,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p4,p5,Registers.get,Registers.set,py]
  have t5 : tickNatural program (state heap next tx b hx hy stack source p5) =
      some ⟨state heap next tx ty hx hy stack source p6,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p5,p6,Registers.get,Registers.set,py]
  have t6 : tickNatural program (state heap next tx ty hx hy stack source p6) =
      some ⟨state heap next tx ty hx hy stack source p7,[],0⟩ := by
    cases borrow <;> cases x <;> simp [tickNatural,program,state,p6,p7,Registers.get,fx,tagBranch]
  have t7 : tickNatural program (state heap next tx ty hx hy stack source p7) =
      some ⟨state heap next tx ty hx hy stack source p8,[],0⟩ := by
    cases borrow <;> cases x <;> cases y <;> simp [tickNatural,program,state,p7,p8,Registers.get,fy,tagBranch]
  have t8 : tickNatural program (state heap next tx ty hx hy stack source p8) =
      some ⟨state heap next tx ty hx hy
        (⟨finishEntry (fullSubtractor x y borrow).1,.r3,⟨tx,ty,hx,hy⟩⟩::stack)
        source (entry (fullSubtractor x y borrow).2),[],0⟩ := by
    cases borrow <;> cases x <;> cases y <;> simp [tickNatural,program,state,p8,entry,finishEntry,fullSubtractor]
  exact NaturalRun.step t0 (NaturalRun.step t1 (NaturalRun.step t2 (NaturalRun.step t3 (NaturalRun.step t4 (NaturalRun.step t5 (NaturalRun.step t6 (NaturalRun.step t7 (NaturalRun.step t8 (NaturalRun.done _)))))))))

private theorem emptyRightPrefix (borrow x : Bool) {heap : NaturalHeap}
    (next a b c d hx tx : ℕ)
    (px : heap[a]? = some (.pair hx tx)) (fx : heap[hx]? = some (.flag x))
    (nil : heap[b]? = some .nil) (stack : List (Frame ℕ 40)) (source : Bits) :
    NaturalRun program 6 (state heap next a b c d stack source (entry borrow)) []
      (state heap next tx b hx d
        (⟨finishEntry (fullSubtractor x false borrow).1,.r3,⟨tx,b,hx,d⟩⟩::stack)
        source (entry (fullSubtractor x false borrow).2)) := by
  let p1 : Fin 40 := if borrow then 10 else 1
  let p2 : Fin 40 := if borrow then 21 else 18
  let p3 : Fin 40 := if borrow then 22 else 19
  let p4 : Fin 40 := if borrow then 23 else 20
  let p5 : Fin 40 := if borrow then (if x then 26 else 29) else (if x then 28 else 26)
  have t0 : tickNatural program (state heap next a b c d stack source (entry borrow)) =
      some ⟨state heap next a b c d stack source p1,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,entry,p1,Registers.get,px,tagBranch]
  have t1 : tickNatural program (state heap next a b c d stack source p1) =
      some ⟨state heap next a b c d stack source p2,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p1,p2,Registers.get,nil,tagBranch]
  have t2 : tickNatural program (state heap next a b c d stack source p2) =
      some ⟨state heap next a b hx d stack source p3,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p2,p3,Registers.get,Registers.set,px]
  have t3 : tickNatural program (state heap next a b hx d stack source p3) =
      some ⟨state heap next tx b hx d stack source p4,[],0⟩ := by
    cases borrow <;> simp [tickNatural,program,state,p3,p4,Registers.get,Registers.set,px]
  have t4 : tickNatural program (state heap next tx b hx d stack source p4) =
      some ⟨state heap next tx b hx d stack source p5,[],0⟩ := by
    cases borrow <;> cases x <;> simp [tickNatural,program,state,p4,p5,Registers.get,fx,tagBranch]
  have t5 : tickNatural program (state heap next tx b hx d stack source p5) =
      some ⟨state heap next tx b hx d
        (⟨finishEntry (fullSubtractor x false borrow).1,.r3,⟨tx,b,hx,d⟩⟩::stack)
        source (entry (fullSubtractor x false borrow).2),[],0⟩ := by
    cases borrow <;> cases x <;> simp [tickNatural,program,state,p5,entry,finishEntry,fullSubtractor]
  exact NaturalRun.step t0 (NaturalRun.step t1 (NaturalRun.step t2 (NaturalRun.step t3 (NaturalRun.step t4 (NaturalRun.step t5 (NaturalRun.done _))))))

private theorem prependReturn {heap : NaturalHeap} {bits : Bits} (digit : Bool)
    (next a b c d : ℕ) (appendAt : next = heap.length) (tail : BoolList heap d bits)
    (saved : Registers ℕ) (pc : Fin 40) (stack : List (Frame ℕ 40)) (source : Bits) :
    let ext : NaturalHeap := [.flag digit,.pair next d]
    NaturalRun program 3
      (state heap next a b c d (⟨pc,.r3,saved⟩::stack) source (finishEntry digit)) []
      (state (heap++ext) (next+2) saved.a saved.b saved.c (next+1) stack source pc) ∧
    BoolList (heap++ext) (next+1) (digit::bits) := by
  dsimp only
  constructor
  · apply execute_sound
    cases digit <;> simp [execute,tickNatural,program,state,finishEntry,allocateNatural,Recipe.cell,
      Registers.get,Registers.set,List.append_assoc,Nat.add_assoc]
  · apply BoolList.cons (head := next) (tail := d)
    · rw [List.getElem?_append_right (by omega)]; simp [appendAt]
    · simp [appendAt]
    · exact boolList_extend tail _

theorem subtract_return {heap : NaturalHeap} {a b : ℕ} {xs ys : Bits}
    (left : BoolList heap a xs) (right : BoolList heap b ys)
    (borrow : Bool) (next c d : ℕ) (appendAt : next = heap.length)
    (saved : Registers ℕ) (pc : Fin 40) (stack : List (Frame ℕ 40)) (source : Bits) :
    ∃ ext root, ext.length = cells xs ∧
      NaturalRun program (steps xs ys)
        (state heap next a b c d (⟨pc,.r3,saved⟩::stack) source (entry borrow)) []
        (state (heap++ext) (next+cells xs) saved.a saved.b saved.c root stack source pc) ∧
      BoolList (heap++ext) root (subtractCore borrow xs ys).1 := by
  induction xs generalizing heap a b ys borrow next c d saved pc stack with
  | nil =>
    cases left with
    | nil absent =>
      refine ⟨[.nil],next,rfl,?_,?_⟩
      · apply execute_sound
        cases borrow <;> simp [execute,tickNatural,program,state,steps,cells,entry,allocateNatural,
          Recipe.cell,Registers.get,Registers.set,tagBranch,absent]
      · apply BoolList.nil
        rw [List.getElem?_append_right (by omega)]
        simp [appendAt]
  | cons x xs ih =>
    cases left with
    | @cons a hx tx x xs px fx lx =>
      let frame : Frame ℕ 40 := ⟨pc,.r3,saved⟩
      cases ys with
      | nil =>
        cases right with
        | nil absent =>
          let digit := (fullSubtractor x false borrow).1
          let nextBorrow := (fullSubtractor x false borrow).2
          obtain ⟨ext,root,length,recursive,tail⟩ := ih lx (BoolList.nil absent) nextBorrow next hx d
            appendAt ⟨tx,b,hx,d⟩ (finishEntry digit) (frame::stack)
          have appendAgain : next+cells xs = (heap++ext).length := by simp [appendAt,length]
          obtain ⟨finish,represented⟩ := prependReturn digit (next+cells xs) tx b hx root appendAgain tail saved pc stack source
          have firstSteps := emptyRightPrefix borrow x next a b c d hx tx px fx absent (frame::stack) source
          refine ⟨ext++[.flag digit,.pair (next+cells xs) root],next+cells xs+1,?_,?_,?_⟩
          · simp [length,cells]; omega
          · have joined := ConcreteExpressionProgram.append_run firstSteps (ConcreteExpressionProgram.append_run recursive finish)
            have time : 6+(steps xs []+3) = steps (x::xs) [] := by simp only [steps]; omega
            have nextCell : next+cells xs+2 = next+cells (x::xs) := by simp only [cells,List.length_cons]; omega
            simpa only [time,nextCell,List.nil_append,List.append_assoc,frame] using joined
          · simpa [subtractCore,digit,nextBorrow,List.append_assoc] using represented
      | cons y ys =>
        cases right with
        | @cons b hy ty y ys py fy ly =>
          let digit := (fullSubtractor x y borrow).1
          let nextBorrow := (fullSubtractor x y borrow).2
          obtain ⟨ext,root,length,recursive,tail⟩ := ih lx ly nextBorrow next hx hy
            appendAt ⟨tx,ty,hx,hy⟩ (finishEntry digit) (frame::stack)
          have appendAgain : next+cells xs = (heap++ext).length := by simp [appendAt,length]
          obtain ⟨finish,represented⟩ := prependReturn digit (next+cells xs) tx ty hx root appendAgain tail saved pc stack source
          have firstSteps := pairPrefix borrow x y next a b c d hx tx hy ty px fx py fy (frame::stack) source
          refine ⟨ext++[.flag digit,.pair (next+cells xs) root],next+cells xs+1,?_,?_,?_⟩
          · simp [length,cells]; omega
          · have joined := ConcreteExpressionProgram.append_run firstSteps (ConcreteExpressionProgram.append_run recursive finish)
            have time : 9+(steps xs ys+3) = steps (x::xs) (y::ys) := by simp only [steps]; omega
            have nextCell : next+cells xs+2 = next+cells (x::xs) := by simp only [cells,List.length_cons]; omega
            simpa only [time,nextCell,List.nil_append,List.append_assoc,frame] using joined
          · simpa [subtractCore,digit,nextBorrow,List.append_assoc] using represented

theorem subtract_high {xs ys : Bits} (borrow : Bool) (initial : NaturalState 40)
    (pc0 : initial.pc = topEntry borrow) (dense : initial.next = initial.heap.length)
    (left : BoolList initial.heap initial.registers.a xs)
    (right : BoolList initial.heap initial.registers.b ys) (stack : initial.stack = []) :
    ∃ final, NaturalRun program (steps xs ys+1) initial [] final ∧
      BoolList final.heap final.registers.d (subtractCore borrow xs ys).1 ∧
      final.source = initial.source ∧ final.pc = 39 ∧ final.stack = [] ∧
      final.next = final.heap.length ∧ tickNatural program final = none := by
  cases initial with
  | mk heap next regs frames pc source =>
    cases regs with
    | mk a b c d =>
      simp only at pc0 dense left right stack
      subst pc
      subst frames
      obtain ⟨ext,root,length,run,rep⟩ := subtract_return left right borrow next c d dense ⟨a,b,c,d⟩ 39 [] source
      have push : tickNatural program (state heap next a b c d [] source (topEntry borrow)) =
          some ⟨state heap next a b c d [⟨39,.r3,⟨a,b,c,d⟩⟩] source (entry borrow),[],0⟩ := by
        cases borrow <;> simp [tickNatural,program,state,topEntry,entry]
      refine ⟨state (heap++ext) (next+cells xs) a b c root [] source 39,
        ?_,rep,rfl,rfl,rfl,?_,?_⟩
      · simpa [state] using NaturalRun.step push run
      · simp [state,dense,length]
      · rfl

end DirectedFlowCutGap.BinarySubtractionProgram
