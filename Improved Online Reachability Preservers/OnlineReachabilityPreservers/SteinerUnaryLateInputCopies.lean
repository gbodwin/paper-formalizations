import OnlineReachabilityPreservers.SteinerStackWordClone
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Duplicate the same original graph and reveal queue for the three native late workers. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

variable (A : Type) [Fintype A] [DecidableEq A] [Inhabited A]

private abbrev LateCopyWorker := steinerStackWordClone A
private abbrev LateCopyState := (steinerStackWordClone Bool).Λ
private instance : Fintype LateCopyState := (steinerStackWordClone Bool).ΛFin
private instance : Fintype (LateCopyWorker A).σ := (LateCopyWorker A).σFin

private inductive LateCopyLabel where
  | clone (stage : Fin 6) (label : LateCopyState)
  | finish
  deriving Fintype

private abbrev LateCopyRegister := Option A
private abbrev LateCopyProgram := StackMachineTag.Program (Fin 10) A LateCopyLabel (LateCopyRegister A)
private abbrev LateCopyTapes := Fin 10 → List A

private def lateCopySource (stage : Fin 6) : Fin 10 := ⟨stage.val%2,by omega⟩
private def lateCopyDestination (stage : Fin 6) : Fin 10 := ⟨2+stage.val,by omega⟩
private def lateCopySlots (stage : Fin 6) : Fin 4 ↪ Fin 10 where
  toFun := ![lateCopySource stage,8,9,lateCopyDestination stage]
  inj' := by
    intro a b same
    have values := congrArg (Fin.val : Fin 10 → ℕ) same
    have limit := stage.isLt
    fin_cases a <;> fin_cases b <;> first | rfl | (dsimp [lateCopySource,lateCopyDestination] at values; omega)

private def lateCopyTag (stage : Fin 6) : StackMachineTag A A (LateCopyWorker A).Λ LateCopyLabel (LateCopyRegister A) (LateCopyRegister A) where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .clone stage
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateCopyEntry : LateCopyState := (steinerStackWordClone Bool).main

private def lateCopyNext (stage : Fin 6) : LateCopyLabel :=
  if more : stage.val+1<6 then .clone ⟨stage.val+1,more⟩ lateCopyEntry else .finish

private def lateCopyProgram : LateCopyLabel → LateCopyProgram A
  | .clone stage label =>
    StackIndexEmbedding.statement (lateCopySlots stage) ((lateCopyTag A stage).returningStatement (lateCopyNext stage) ((LateCopyWorker A).m label))
  | .finish => TM2.Stmt.halt

/-- Supply one copy of each original input to each of the three native late workers. -/
abbrev steinerUnaryLateInputCopiesMachine : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 2
  Γ _ := A
  Λ := LateCopyLabel
  σ := LateCopyRegister A
  main := .clone 0 lateCopyEntry
  initialState := none
  m := lateCopyProgram A

private abbrev LateCopyHost := steinerUnaryLateInputCopiesMachine A
private abbrev LateCopyRun (first last : (LateCopyHost A).Cfg) (ticks : ℕ) :=
  EvalsToInTime (LateCopyHost A).step first (some last) ticks

private def lateCopyWord (stage : ℕ) (raw queue : List A) : List A := if stage%2=0 then raw else queue
private def lateCopyTable (filled : ℕ) (raw queue : List A) : LateCopyTapes A := fun p =>
  if p=0 then raw
  else if p=1 then queue
  else if 2≤p.val ∧ p.val<filled+2 then lateCopyWord A (p.val-2) raw queue
  else []

private def lateCopyCfg (phase : Option LateCopyLabel) (tapes : LateCopyTapes A) : (LateCopyHost A).Cfg :=
  ⟨phase,none,tapes⟩

/-- The native copies begin with only two live input words. -/
def steinerUnaryLateInputCopiesStart (raw queue : List A) : (LateCopyHost A).Cfg :=
  lateCopyCfg A (some (.clone 0 lateCopyEntry)) (lateCopyTable A 0 raw queue)

/-- The six consecutive output tapes pair the same raw input and queue in chronological order. -/
def steinerUnaryLateInputCopiesHalted (raw queue : List A) : (LateCopyHost A).Cfg :=
  lateCopyCfg A none ![raw,queue,raw,queue,raw,queue,raw,queue,[],[]]

omit [Fintype A] [DecidableEq A] [Inhabited A] in
private theorem lateCopyTableWrite (stage : Fin 6) (raw queue : List A) :
    Function.update (lateCopyTable A stage.val raw queue) (lateCopyDestination stage)
      (lateCopyWord A stage.val raw queue)=lateCopyTable A (stage.val+1) raw queue := by
  funext p
  by_cases written : p=lateCopyDestination stage
  · subst p
    rw [Function.update_self]
    have first : lateCopyDestination stage≠0 := by
      intro equal
      have v := congrArg (Fin.val : Fin 10 → ℕ) equal
      change 2+stage.val=0 at v
      omega
    have second : lateCopyDestination stage≠1 := by
      intro equal
      have v := congrArg (Fin.val : Fin 10 → ℕ) equal
      change 2+stage.val=1 at v
      omega
    rw [lateCopyTable,ite_eq_right first,ite_eq_right second]
    change lateCopyWord A stage.val raw queue=
      if 2≤2+stage.val ∧ 2+stage.val<stage.val+1+2 then lateCopyWord A (2+stage.val-2) raw queue else []
    have within : 2≤2+stage.val ∧ 2+stage.val<stage.val+1+2 := by omega
    rw [ite_eq_left within,show 2+stage.val-2=stage.val by omega]
  · rw [Function.update_of_ne written]
    have unequal : p.val≠2+stage.val := fun v => written (Fin.ext v)
    have same : (2≤p.val ∧ p.val<stage.val+2) ↔ (2≤p.val ∧ p.val<stage.val+1+2) := by omega
    simp only [lateCopyTable,same]

omit [Fintype A] [DecidableEq A] [Inhabited A] in
private theorem lateCopySourceWord (stage : Fin 6) (raw queue : List A) :
    lateCopyTable A stage.val raw queue (lateCopySource stage)=lateCopyWord A stage.val raw queue := by
  if first : stage.val%2=0 then
    have port : lateCopySource stage=0 := Fin.ext first
    simp only [port,lateCopyTable,ite_true,lateCopyWord,first]
  else
    have second : stage.val%2=1 := by omega
    have port : lateCopySource stage=1 := Fin.ext second
    simp only [port,lateCopyTable,show (1 : Fin 10)≠0 by decide,ite_false,ite_true,lateCopyWord,first]

omit [Fintype A] [DecidableEq A] [Inhabited A] in
private theorem lateCopyFresh (stage : Fin 6) (raw queue : List A) :
    lateCopyTable A stage.val raw queue 8=[] ∧ lateCopyTable A stage.val raw queue 9=[] ∧
      lateCopyTable A stage.val raw queue (lateCopyDestination stage)=[] := by
  have no8 : ¬(2≤(8 : Fin 10).val ∧ (8 : Fin 10).val<stage.val+2) := by omega
  have no9 : ¬(2≤(9 : Fin 10).val ∧ (9 : Fin 10).val<stage.val+2) := by omega
  have first : lateCopyDestination stage≠0 := fun eq => by
    have v := congrArg (Fin.val : Fin 10 → ℕ) eq
    change 2+stage.val=0 at v
    omega
  have second : lateCopyDestination stage≠1 := fun eq => by
    have v := congrArg (Fin.val : Fin 10 → ℕ) eq
    change 2+stage.val=1 at v
    omega
  refine ⟨?_,?_,?_⟩
  · rw [lateCopyTable,ite_eq_right (show (8 : Fin 10)≠0 by decide),ite_eq_right (show (8 : Fin 10)≠1 by decide),ite_eq_right no8]
  · rw [lateCopyTable,ite_eq_right (show (9 : Fin 10)≠0 by decide),ite_eq_right (show (9 : Fin 10)≠1 by decide),ite_eq_right no9]
  · rw [lateCopyTable,ite_eq_right first,ite_eq_right second]
    have notHere : ¬(2≤2+stage.val ∧ 2+stage.val<stage.val+2) := by omega
    exact ite_eq_right notHere

private noncomputable def lateCopyOne (stage : Fin 6) (raw queue : List A) :
    let word := lateCopyWord A stage.val raw queue
    LateCopyRun A (lateCopyCfg A (some (.clone stage lateCopyEntry)) (lateCopyTable A stage.val raw queue))
      (lateCopyCfg A (some (lateCopyNext stage)) (lateCopyTable A (stage.val+1) raw queue)) (3*word.length+3) := by
  intro word
  let before := lateCopyTable A stage.val raw queue
  let after := lateCopyTable A (stage.val+1) raw queue
  let childStart := steinerStackWordCloneStart word []
  let childDone := steinerStackWordCloneHalted word []
  let mount := StackIndexEmbedding.mountedReturn (lateCopySlots stage) (lateCopyTag A stage) (lateCopyNext stage) before
  have run := StackIndexEmbedding.mountedReturn_run (lateCopySlots stage) (lateCopyTag A stage) (lateCopyNext stage) before
    (base := (LateCopyWorker A).m) (host := lateCopyProgram A) (fun _ => rfl) (steinerStackWordClone_run word [])
  change LateCopyRun A (mount childStart) (mount childDone) _ at run
  have initial : mount childStart=lateCopyCfg A (some (.clone stage lateCopyEntry)) before := by
    apply congrArg (fun t : LateCopyTapes A => (⟨some (.clone stage lateCopyEntry),none,t⟩ : (LateCopyHost A).Cfg))
    change StackIndexEmbedding.tapesAt (lateCopySlots stage) (fun j => (childStart.stk j).map id) before=before
    simp only [List.map_id]
    funext p
    by_cases mapped : ∃ j,lateCopySlots stage j=p
    · obtain ⟨j,rfl⟩ := mapped
      rw [StackIndexEmbedding.tapesAt_image]
      have fresh := lateCopyFresh A stage raw queue
      fin_cases j
      · exact (lateCopySourceWord A stage raw queue).symm
      · exact fresh.1.symm
      · exact fresh.2.1.symm
      · exact fresh.2.2.symm
    · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun j eq => mapped ⟨j,eq⟩)
  have returned : mount childDone=lateCopyCfg A (some (lateCopyNext stage)) after := by
    apply congrArg (fun t : LateCopyTapes A => (⟨some (lateCopyNext stage),none,t⟩ : (LateCopyHost A).Cfg))
    change StackIndexEmbedding.tapesAt (lateCopySlots stage) (fun j => (childDone.stk j).map id) before=after
    have write : Function.update before (lateCopyDestination stage) word=after := lateCopyTableWrite A stage raw queue
    rw [← write]
    simp only [List.map_id]
    funext p
    by_cases mapped : ∃ j,lateCopySlots stage j=p
    · obtain ⟨j,rfl⟩ := mapped
      rw [StackIndexEmbedding.tapesAt_image]
      have fresh := lateCopyFresh A stage raw queue
      fin_cases j
      · have apart : lateCopySource stage≠lateCopyDestination stage := fun equal => by
          have v := congrArg (Fin.val : Fin 10 → ℕ) equal
          change stage.val%2=2+stage.val at v
          omega
        change word=Function.update before (lateCopyDestination stage) word (lateCopySource stage)
        rw [Function.update_of_ne apart]
        exact (lateCopySourceWord A stage raw queue).symm
      · have apart : (8 : Fin 10)≠lateCopyDestination stage := fun equal => by
          have v := congrArg (Fin.val : Fin 10 → ℕ) equal
          change 8=2+stage.val at v
          omega
        change ([] : List A)=Function.update before (lateCopyDestination stage) word 8
        rw [Function.update_of_ne apart]
        exact fresh.1.symm
      · have apart : (9 : Fin 10)≠lateCopyDestination stage := fun equal => by
          have v := congrArg (Fin.val : Fin 10 → ℕ) equal
          change 9=2+stage.val at v
          omega
        change ([] : List A)=Function.update before (lateCopyDestination stage) word 9
        rw [Function.update_of_ne apart]
        exact fresh.2.1.symm
      · change word++[]=Function.update before (lateCopyDestination stage) word (lateCopyDestination stage)
        rw [Function.update_self,List.append_nil]
    · have away (j : Fin 4) : lateCopySlots stage j≠p := fun eq => mapped ⟨j,eq⟩
      have different : p≠lateCopyDestination stage := fun eq => away 3 eq.symm
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ away,Function.update_of_ne different]
  rwa [initial,returned] at run

private def lateCopyThen {first middle last : (LateCopyHost A).Cfg} {x y : ℕ}
    (before : LateCopyRun A first middle x) (after : LateCopyRun A middle last y) : LateCopyRun A first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- Six verified copies take linear time in the original graph and reveal words. -/
noncomputable def steinerUnaryLateInputCopiesMachine_run (raw queue : List A) :
    LateCopyRun A (steinerUnaryLateInputCopiesStart A raw queue)
      (steinerUnaryLateInputCopiesHalted A raw queue) (9*(raw.length+queue.length)+19) := by
  have first := lateCopyOne A 0 raw queue
  have second := lateCopyOne A 1 raw queue
  have third := lateCopyOne A 2 raw queue
  have fourth := lateCopyOne A 3 raw queue
  have fifth := lateCopyOne A 4 raw queue
  have sixth := lateCopyOne A 5 raw queue
  let out := ![raw,queue,raw,queue,raw,queue,raw,queue,[],[]]
  have allTapes : lateCopyTable A 6 raw queue=out := by
    funext p
    fin_cases p <;> rfl
  have halt : LateCopyRun A (lateCopyCfg A (some .finish) (lateCopyTable A 6 raw queue))
      (steinerUnaryLateInputCopiesHalted A raw queue) 1 := by
    rw [allTapes]
    exact ⟨⟨1,rfl⟩,le_rfl⟩
  have all := lateCopyThen A (lateCopyThen A (lateCopyThen A (lateCopyThen A (lateCopyThen A (lateCopyThen A first second) third)
    fourth) fifth) sixth) halt
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change (3*raw.length+3)+(3*queue.length+3)+(3*raw.length+3)+(3*queue.length+3)+(3*raw.length+3)+(3*queue.length+3)+1 ≤ _
  omega

end OnlineReachabilityPreservers
