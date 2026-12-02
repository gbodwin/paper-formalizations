import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerThinModuloSampling
import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine

/-! Obtain the fixed fair-bit block width from the preserved unary arc count. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinWidthConvert := steinerUnaryBinaryWordMachine
private abbrev ThinWidthPorts := Fin 6
private abbrev ThinWidthSymbol := Option Bool
private abbrev ThinWidthWord := List ThinWidthSymbol

private instance : Fintype ThinWidthConvert.Λ := ThinWidthConvert.ΛFin

private inductive ThinWidthLabel where
  | copy | restore | predecessor
  | binary (state : ThinWidthConvert.Λ)
  | count
  deriving Fintype

private abbrev ThinWidthRegister := Option ThinWidthSymbol
private abbrev ThinWidthCode := StackMachineTag.Program ThinWidthPorts ThinWidthSymbol ThinWidthLabel ThinWidthRegister

private def thinWidthBinaryEntry : ThinWidthLabel := .binary ThinWidthConvert.main
private def thinWidthSlots : Fin 4 ↪ ThinWidthPorts := ⟨![2,1,3,4],by decide⟩

private def thinWidthCopy :
    StackWordCopy ThinWidthPorts ThinWidthSymbol ThinWidthLabel ThinWidthRegister where
  source := 0
  scratch := 1
  destination := 2
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .predecessor
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinWidthTag :
    StackMachineTag Bool ThinWidthSymbol ThinWidthConvert.Λ ThinWidthLabel (Option Bool) ThinWidthRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister := fun value => value.map some
  readRegister := fun value => value.bind id
  writeLabel := .binary
  read_written_symbol _ := rfl
  read_written_register value := by cases value <;> rfl

private def thinWidthProgram : ThinWidthLabel → ThinWidthCode
  | .copy => thinWidthCopy.scanCode
  | .restore => thinWidthCopy.restorePart.code
  | .predecessor => pop 2 (fun _ _ => none) (goto fun _ => thinWidthBinaryEntry)
  | .binary state => StackIndexEmbedding.statement thinWidthSlots
      (thinWidthTag.returningStatement .count (ThinWidthConvert.m state))
  | .count => pop 4 (fun _ token => token) <|
      branch Option.isSome
        (push 5 (fun _ => some true) (push 5 (fun _ => some true) (load (fun _ => none) (goto fun _ => .count))))
        (load (fun _ => none) halt)

/-- Preserve the unary arc count and write two tallies for each digit of its predecessor. -/
abbrev steinerUnaryThinModuloWidthMachine : FinTM2 where
  K := ThinWidthPorts
  k₀ := 0
  k₁ := 5
  Γ _ := ThinWidthSymbol
  Λ := ThinWidthLabel
  σ := ThinWidthRegister
  main := .copy
  initialState := none
  m := thinWidthProgram

private abbrev ThinWidthHost := steinerUnaryThinModuloWidthMachine
private abbrev ThinWidthRun (first last : ThinWidthHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinWidthHost.step first (some last) time

private def thinWidthTallies (value : ℕ) : ThinWidthWord := List.replicate value (some true)

private def thinWidthTapes (m : ℕ) (work : ThinWidthWord) (bits : List Bool) (out : ℕ) :
    ThinWidthPorts → ThinWidthWord :=
  ![thinWidthTallies m,[],work,[],bits.map some,thinWidthTallies out]

private def thinWidthCfg (phase : Option ThinWidthLabel) (m : ℕ) (work : ThinWidthWord)
    (bits : List Bool) (out : ℕ) : ThinWidthHost.Cfg :=
  ⟨phase,none,thinWidthTapes m work bits out⟩

def steinerUnaryThinModuloWidthStart (m : ℕ) : ThinWidthHost.Cfg :=
  thinWidthCfg (some ThinWidthHost.main) m [] [] 0

def steinerUnaryThinModuloWidthHalted (m width : ℕ) : ThinWidthHost.Cfg :=
  thinWidthCfg none m [] [] width

private def thinWidthThen {first middle last : ThinWidthHost.Cfg} {x y : ℕ}
    (before : ThinWidthRun first middle x) (after : ThinWidthRun middle last y) : ThinWidthRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinWidthSetWork (m : ℕ) (old new : ThinWidthWord) :
    Function.update (thinWidthTapes m old [] 0) 2 new=thinWidthTapes m new [] 0 := by
  funext i
  fin_cases i <;> rfl

private def thinWidthCopyRun (m : ℕ) :
    ThinWidthRun (steinerUnaryThinModuloWidthStart m)
      (thinWidthCfg (some .predecessor) m (thinWidthTallies m) [] 0) (2*m+2) := by
  let start := thinWidthTapes m [] [] 0
  have copied := thinWidthCopy.run (host := thinWidthProgram) rfl rfl (thinWidthTallies m) start rfl rfl
  change ThinWidthRun _ ⟨some ThinWidthLabel.predecessor,none,
    Function.update (thinWidthTapes m [] [] 0) 2 ((thinWidthTallies m).reverse++[])⟩ (2*(thinWidthTallies m).length+2) at copied
  simp only [thinWidthTallies,List.reverse_replicate,List.append_nil,List.length_replicate,thinWidthSetWork] at copied
  exact copied

private def thinWidthPredecessorRun (m : ℕ) :
    ThinWidthRun (thinWidthCfg (some .predecessor) m (thinWidthTallies m) [] 0)
      (thinWidthCfg (some thinWidthBinaryEntry) m (thinWidthTallies (m-1)) [] 0) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some ⟨some thinWidthBinaryEntry,none,Function.update (thinWidthTapes m (thinWidthTallies m) [] 0)
    2 (thinWidthTallies m).tail⟩ : Option ThinWidthHost.Cfg)=_
  have tail : (thinWidthTallies m).tail=thinWidthTallies (m-1) := by cases m <;> rfl
  rw [tail,thinWidthSetWork]
  rfl

private theorem thinWidthMounted (m : ℕ) (word : ThinWidthWord) (bits : List Bool) :
    StackIndexEmbedding.tapesAt thinWidthSlots ![word,[],[],bits.map some] (thinWidthTapes m [] [] 0) =
      thinWidthTapes m word bits 0 := by
  funext port
  by_cases mounted : ∃ i, thinWidthSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have off (i : Fin 4) : thinWidthSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    fin_cases port
    · rfl
    · exact (off 1 rfl).elim
    · exact (off 0 rfl).elim
    · exact (off 2 rfl).elim
    · exact (off 3 rfl).elim
    · rfl

private noncomputable def thinWidthBinaryRun (m : ℕ) :
    ThinWidthRun (thinWidthCfg (some thinWidthBinaryEntry) m (thinWidthTallies (m-1)) [] 0)
      (thinWidthCfg (some .count) m [] (m-1).bits 0) (4*(m-1)+2) := by
  let value := m-1
  let input := encodeSteinerUnaryProductCount value
  let base := thinWidthTapes m [] [] 0
  have run := steinerUnaryBinaryWordMachine_run value
  change EvalsToInTime ThinWidthConvert.step (initList ThinWidthConvert input)
    (some (haltList ThinWidthConvert value.bits)) (4*value+2) at run
  have mounted := StackIndexEmbedding.mountedReturn_run thinWidthSlots thinWidthTag .count base
    (base := ThinWidthConvert.m) (host := thinWidthProgram) (fun _ => rfl) run
  change ThinWidthRun
    ⟨some thinWidthBinaryEntry,none,StackIndexEmbedding.tapesAt thinWidthSlots
      (fun i => ((initList ThinWidthConvert input).stk i).map some) base⟩
    ⟨some .count,none,StackIndexEmbedding.tapesAt thinWidthSlots
      (fun i => ((haltList ThinWidthConvert value.bits).stk i).map some) base⟩ _ at mounted
  have ready : (fun i : Fin 4 => ((initList ThinWidthConvert input).stk i).map some) =
      ![thinWidthTallies value,[],[],[]] := by
    funext i
    fin_cases i
    · change (List.replicate value true).map some=thinWidthTallies value
      simp only [thinWidthTallies,List.map_replicate]
    · rfl
    · rfl
    · rfl
  have done : (fun i : Fin 4 => ((haltList ThinWidthConvert value.bits).stk i).map some) =
      ![[],[],[],value.bits.map some] := by
    funext i
    fin_cases i <;> rfl
  have first := thinWidthMounted m (thinWidthTallies value) []
  have last := thinWidthMounted m [] value.bits
  change StackIndexEmbedding.tapesAt thinWidthSlots ![thinWidthTallies value,[],[],[]] base = _ at first
  change StackIndexEmbedding.tapesAt thinWidthSlots ![[],[],[],value.bits.map some] base = _ at last
  rw [ready,done,first,last] at mounted
  exact mounted

private theorem thinWidthUpdateTally (m out : ℕ) (first : Bool) (rest : List Bool) :
    Function.update (Function.update (thinWidthTapes m [] (first::rest) out) 4 (rest.map some))
      5 (thinWidthTallies (out+2))=thinWidthTapes m [] rest (out+2) := by
  funext i
  fin_cases i <;> rfl

private def thinWidthReadOne (m out : ℕ) (first : Bool) (rest : List Bool) :
    ThinWidthRun (thinWidthCfg (some .count) m [] (first::rest) out)
      (thinWidthCfg (some .count) m [] rest (out+2)) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let tapes := thinWidthTapes m [] (first::rest) out
  have source : tapes 4 = some first::rest.map some := rfl
  have output : tapes 5 = thinWidthTallies out := rfl
  change some (TM2.stepAux (thinWidthProgram .count) none tapes) = _
  simp only [thinWidthProgram,TM2.stepAux,source,List.head?_cons,List.tail_cons,Option.isSome_some,
    Function.update_self,Function.update_idem,Function.update_of_ne (by decide : (5 : ThinWidthPorts)≠4),output]
  change (some ⟨some ThinWidthLabel.count,none,Function.update
    (Function.update (thinWidthTapes m [] (first::rest) out) 4 (rest.map some))
    5 (thinWidthTallies (out+2))⟩ : Option ThinWidthHost.Cfg)=_
  rw [thinWidthUpdateTally]
  rfl

private def thinWidthCount (m : ℕ) (bits : List Bool) (out : ℕ) :
    ThinWidthRun (thinWidthCfg (some .count) m [] bits out)
      (steinerUnaryThinModuloWidthHalted m (2*bits.length+out)) (bits.length+1) := by
  induction bits generalizing out with
  | nil =>
    refine ⟨⟨1,?_⟩,by simp⟩
    change (some ⟨none,none,Function.update (thinWidthTapes m [] [] out) 4 ([] : ThinWidthWord)⟩ :
      Option ThinWidthHost.Cfg)=_
    have empty : thinWidthTapes m [] [] out 4 = [] := rfl
    have same := Function.update_eq_self (4 : ThinWidthPorts) (thinWidthTapes m [] [] out)
    rw [empty] at same
    rw [same]
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
    rfl
  | cons first rest ih =>
    have run := thinWidthThen (thinWidthReadOne m out first rest) (ih (out+2))
    have width : 2*rest.length+(out+2)=2*(first::rest).length+out := by
      simp only [List.length_cons,Nat.mul_succ]
      omega
    rw [width] at run
    simpa only [List.length_cons,Nat.add_comm 1 (rest.length+1)] using run

/-- Return the exact fair-bit block width in a linear number of transitions. -/
noncomputable def steinerUnaryThinModuloWidthMachine_run (m : ℕ) :
    ThinWidthRun (steinerUnaryThinModuloWidthStart m)
      (steinerUnaryThinModuloWidthHalted m (thinModuloWidth m)) (7*m+6) := by
  have all := thinWidthThen (thinWidthThen (thinWidthThen (thinWidthCopyRun m) (thinWidthPredecessorRun m))
    (thinWidthBinaryRun m)) (thinWidthCount m (m-1).bits 0)
  have width : 2*(m-1).bits.length+0 = thinModuloWidth m := by
    simp only [thinModuloWidth,uniformProposalWidth,Nat.size_eq_bits_len,Nat.add_zero]
  rw [width] at all
  have binarySize : (m-1).bits.length≤m-1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have predLe := Nat.sub_le m 1
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  omega

end OnlineReachabilityPreservers
