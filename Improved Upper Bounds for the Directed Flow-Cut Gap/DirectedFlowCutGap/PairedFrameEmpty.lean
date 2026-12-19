import DirectedFlowCutGap.PairedFrameAddressed

/-! A missing dimension word must not cause a stopped field read
to be accepted as a complete frame. -/
namespace DirectedFlowCutGap.PairedFrameEmpty
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open PairedFrameStream (program initial bounded gas writer)
open PairedFrameMachine (st)
open PairedFrameAddressed (dispatch resume)
open PairedFrameCodec (limit)
open AddressedPackedStateImport (load load_spec)
open AddressedCachedRunBudget (execute_paid)
open AddressedCachedController (execute Machine Execution)
open ReferenceProgramLabels (state)
open HeapPairEmit (run_append)

theorem reject {n : ℕ} {m : Machine 57 × ℕ} {last : Execution 57}
    {packed : Option (Machine 57 × ℕ)} (src : Bits) (loaded : packed = some m)
    (ran : execute program (gas (limit n)) m.1 = some last) (bad : last.state.pc ≠ 44) :
    (resume n src packed).1 = none := by
  simp only [resume,loaded,ran,ite_eq_right bad]

set_option maxRecDepth 4096 in
theorem stops (tape : Bits) :
    ∃ q out, Run program 8 q (initial (false::tape)) [.request false] out ∧
      tick program out = none ∧ out.pc = 34 ∧ out.source = tape := by
  obtain ⟨h,root,stored,_,front⟩ := PairedFrameStream.load [] tape
  cases stored with
  | nil hp =>
    let aug : NaturalHeap := h ++ [.flag true,.flag false]
    let start := state writer (st h tape 0 root 0 root 0)
    let mid := state writer (st (h++[.flag true]) tape 0 root h.length root 1)
    let stop := state writer (st aug tape 0 root h.length (h.length+1) 2)
    have yes : tickNatural program start = some ⟨mid,[],0⟩ := by
      change some (allocateNatural start .r2 (.flag true) 33) = _
      simp [start,mid,allocateNatural,st,state,Registers.set,writer]
    have no : tickNatural program mid = some ⟨stop,[],0⟩ := by
      change some (allocateNatural mid .r3 (.flag false) 34) = _
      simp [mid,stop,aug,allocateNatural,st,state,Registers.set,writer,Nat.add_assoc]
    have atNil : aug[root]? = some .nil := PackedBooleanConstructor.lookup_extend hp _
    have halt : tickNatural program stop = none := by
      have inst : program stop.pc = .field .r0 .r1 false 35 := rfl
      rw [tickNatural,inst]
      simp [stop,state,st,Registers.get,atNil]
    have trace : NaturalRun program 8 (eraseState (initial (false :: tape))) [.request false] stop :=
      run_append front (.step yes (.step no (.done _)))
    obtain ⟨q,out,exec,eq,last,_,src⟩ := terminating_simulation (bounded _) trace halt
    rw [attempt_result] at last
    refine ⟨q,out,exec,last,?_,src⟩
    change (eraseState out).pc = 34
    rw [eq]
    rfl

attribute [local irreducible] load program execute in
theorem empty_rejected (n : ℕ) (tape : Bits) : (dispatch n (false::tape)).1 = none := by
  obtain ⟨m,loaded,rep,extent,_,_⟩ := load_spec (initial (false::tape)) (bounded _) rfl
  obtain ⟨q,out,r,halt,pc,_⟩ := stops tape
  have fits : 8 ≤ gas (limit n) := by unfold gas; omega
  obtain ⟨last,_,ran,after,_⟩ := execute_paid r halt (bounded _) m.1 rep extent _ fits
  have wrong : last.state.pc ≠ 44 := by rw [after.pc,pc]; decide
  exact reject _ loaded ran wrong

end DirectedFlowCutGap.PairedFrameEmpty
