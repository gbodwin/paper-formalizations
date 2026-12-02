import OnlineReachabilityPreservers.SteinerSeedWordValues
import OnlineReachabilityPreservers.SteinerUnaryThinSeedBlockResidue

/-! Decode the marked fair-bit blocks, leaving the separator and unused input in place. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinSeedBatchWorker := steinerUnaryThinSeedBlockResidueMachine
private abbrev ThinSeedBatchPort := Fin 19
private abbrev ThinSeedBatchSymbol := SteinerSeedWordsSymbol
private abbrev ThinSeedBatchWord := List ThinSeedBatchSymbol

private instance : Fintype ThinSeedBatchWorker.Λ := ThinSeedBatchWorker.ΛFin
private instance : Fintype ThinSeedBatchWorker.σ := ThinSeedBatchWorker.σFin

private inductive ThinSeedBatchLabel where
  | next
  | decode (state : ThinSeedBatchWorker.Λ)
  | emit
  | clear
  deriving Fintype

private abbrev ThinSeedBatchRegister := Option ThinSeedBatchSymbol × ThinSeedBatchWorker.σ
private abbrev ThinSeedBatchCode := StackMachineTag.Program ThinSeedBatchPort ThinSeedBatchSymbol
  ThinSeedBatchLabel ThinSeedBatchRegister

private def thinSeedBatchSeen (word : Option ThinSeedBatchSymbol) : ThinSeedBatchRegister :=
  (word,ThinSeedBatchWorker.initialState)

private def thinSeedBatchInitial : ThinSeedBatchRegister := thinSeedBatchSeen none
private def thinSeedBatchSlots : Fin 18 ↪ ThinSeedBatchPort := Fin.castAddEmb 1
private def thinSeedBatchEntry : ThinSeedBatchLabel := .decode ThinSeedBatchWorker.main
private def thinSeedBatchBit (bit : Bool) : ThinSeedBatchSymbol := Sum.inr (some bit)
private def thinSeedBatchMark : ThinSeedBatchSymbol := Sum.inr none
private def thinSeedBatchEnd : ThinSeedBatchSymbol := Sum.inl false

private def thinSeedBatchHasRow : Option ThinSeedBatchSymbol → Bool
  | some (Sum.inr _) => true
  | _ => false

private def thinSeedBatchGoto (phase : ThinSeedBatchLabel) : ThinSeedBatchCode :=
  load (fun _ => thinSeedBatchInitial) (goto (fun _ => phase))

private def thinSeedBatchTag : StackMachineTag ThinSeedBatchSymbol ThinSeedBatchSymbol
    ThinSeedBatchWorker.Λ ThinSeedBatchLabel ThinSeedBatchWorker.σ ThinSeedBatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (none,state)
  readRegister := Prod.snd
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinSeedBatchEmitter :
    StackPrefixMove ThinSeedBatchPort ThinSeedBatchSymbol ThinSeedBatchLabel ThinSeedBatchRegister where
  source := 15
  destination := 18
  apart := by decide
  delimiter := none
  insert := [thinSeedBatchMark]
  again := .emit
  after := some .clear
  initial := thinSeedBatchInitial
  record := thinSeedBatchSeen
  read := Prod.fst
  read_record _ := rfl

private def thinSeedBatchProgram : ThinSeedBatchLabel → ThinSeedBatchCode
  | .next => peek 16 (fun _ => thinSeedBatchSeen) <|
      branch (fun r => thinSeedBatchHasRow r.1) (thinSeedBatchGoto thinSeedBatchEntry)
        (load (fun _ => thinSeedBatchInitial) halt)
  | .decode state => StackIndexEmbedding.statement thinSeedBatchSlots
      (thinSeedBatchTag.returningStatement .emit (ThinSeedBatchWorker.m state))
  | .emit => thinSeedBatchEmitter.code
  | .clear => pop 13 (fun _ => thinSeedBatchSeen) <|
      branch (fun r => r.1.isSome) (thinSeedBatchGoto .clear) (thinSeedBatchGoto .next)

/-- Decode each framed word using the restored divisor and archive its residue. -/
abbrev steinerUnaryThinSeedResiduesMachine : FinTM2 where
  K := ThinSeedBatchPort
  k₀ := 16
  k₁ := 18
  Γ _ := ThinSeedBatchSymbol
  Λ := ThinSeedBatchLabel
  σ := ThinSeedBatchRegister
  main := .next
  initialState := thinSeedBatchInitial
  m := thinSeedBatchProgram

private abbrev ThinSeedBatchHost := steinerUnaryThinSeedResiduesMachine
private abbrev ThinSeedBatchRun (first last : ThinSeedBatchHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinSeedBatchHost.step first (some last) time

private def thinSeedBatchTapes (low : Fin 18 → ThinSeedBatchWord) (archive : ThinSeedBatchWord)
    (port : ThinSeedBatchPort) : ThinSeedBatchWord :=
  Fin.addCases (m := 18) (n := 1) (motive := fun _ => ThinSeedBatchWord) low (fun _ => archive) port

private def thinSeedBatchCfg (phase : Option ThinSeedBatchLabel) (tapes : ThinSeedBatchPort → ThinSeedBatchWord) :
    ThinSeedBatchHost.Cfg := ⟨phase,thinSeedBatchInitial,tapes⟩

private def thinSeedBatchBase (m : ℕ) (queue archive : ThinSeedBatchWord) :
    ThinSeedBatchPort → ThinSeedBatchWord :=
  thinSeedBatchTapes (steinerUnaryThinSeedBlockResidueReady m queue).stk archive

def steinerUnaryThinSeedResiduesStart (m : ℕ) (queue archive : ThinSeedBatchWord) : ThinSeedBatchHost.Cfg :=
  thinSeedBatchCfg (some .next) (thinSeedBatchBase m queue archive)

def steinerUnaryThinSeedResiduesHalted (m : ℕ) (queue archive : ThinSeedBatchWord) : ThinSeedBatchHost.Cfg :=
  thinSeedBatchCfg none (thinSeedBatchBase m queue archive)

/-- Only the saved divisor, the input queue, and the residue archive are live between calls. -/
theorem steinerUnaryThinSeedResiduesStart_tapes (m : ℕ) (queue archive : ThinSeedBatchWord) :
    (steinerUnaryThinSeedResiduesStart m queue archive).stk =
      fun slot => if slot=14 then List.replicate m (thinSeedBatchBit true)
        else if slot=16 then queue else if slot=18 then archive else [] := by
  funext slot
  fin_cases slot <;> try rfl
  change (List.replicate m (some true)).map Sum.inr = List.replicate m (thinSeedBatchBit true)
  rw [List.map_replicate]
  rfl

theorem steinerUnaryThinSeedResiduesHalted_tapes (m : ℕ) (queue archive : ThinSeedBatchWord) :
    (steinerUnaryThinSeedResiduesHalted m queue archive).stk =
      (steinerUnaryThinSeedResiduesStart m queue archive).stk := rfl

/-- Frame big-endian blocks, with a tag separating them from the unread suffix. -/
def encodeSteinerThinSeedResidueQueue (blocks : List (List Bool)) (tail : ThinSeedBatchWord) : ThinSeedBatchWord :=
  (blocks.flatMap fun bits => bits.map thinSeedBatchBit ++ [thinSeedBatchMark]) ++ thinSeedBatchEnd :: tail

theorem encodeSteinerThinSeedResidueQueue_framed {width : ℕ} (rows : List (Fin width → Bool)) (tail : List Bool) :
    encodeSteinerSeedWordRows width (rows.map (uniformBitsEquiv width)) tail =
      encodeSteinerThinSeedResidueQueue (rows.map List.ofFn) (tail.map thinSeedBatchBit) := by
  simp only [encodeSteinerSeedWordRows,encodeSteinerThinSeedResidueQueue,List.flatMap_map,Equiv.symm_apply_apply]
  rfl

/-- Emit the residues in chronological order with low-first bits and one marker per rank. -/
def encodeSteinerThinSeedRanks (ranks : List ℕ) : ThinSeedBatchWord :=
  ranks.flatMap fun rank => rank.bits.map thinSeedBatchBit ++ [thinSeedBatchMark]

private def thinSeedBatchRank (value m : ℕ) : ThinSeedBatchWord :=
  (value%m).bits.map thinSeedBatchBit

private def thinSeedBatchQuotient (value m : ℕ) : ThinSeedBatchWord :=
  List.replicate (value/m) (thinSeedBatchBit true)

private def thinSeedBatchAppend (value m : ℕ) (archive : ThinSeedBatchWord) : ThinSeedBatchWord :=
  thinSeedBatchMark :: (thinSeedBatchRank value m).reverse ++ archive

/-- The newest residue record is placed first, with the bits of that record reversed. -/
def steinerThinSeedResidueArchive (m : ℕ) (blocks : List (List Bool)) (archive : ThinSeedBatchWord) :
    ThinSeedBatchWord :=
  blocks.foldl (fun saved word => thinSeedBatchAppend (binaryWordValue word.reverse) m saved) archive

theorem steinerThinSeedResidueArchive_reverse (m : ℕ) (blocks : List (List Bool)) (archive : ThinSeedBatchWord) :
    steinerThinSeedResidueArchive m blocks archive =
      (encodeSteinerThinSeedRanks (blocks.map fun bits => binaryWordValue bits.reverse%m)).reverse ++ archive := by
  induction blocks generalizing archive with
  | nil => rfl
  | cons bits rest ih =>
    change steinerThinSeedResidueArchive m rest (thinSeedBatchAppend (binaryWordValue bits.reverse) m archive)=_
    rw [ih]
    simp only [encodeSteinerThinSeedRanks,List.map_cons,List.flatMap_cons,List.reverse_append,List.reverse_cons,
      List.singleton_append,List.append_assoc,thinSeedBatchAppend,thinSeedBatchRank]

private theorem thinSeedBatchMounted (low : Fin 18 → ThinSeedBatchWord) (archive : ThinSeedBatchWord) :
    StackIndexEmbedding.tapesAt thinSeedBatchSlots low (thinSeedBatchTapes (fun _ => []) archive) =
      thinSeedBatchTapes low archive := by
  funext port
  refine Fin.addCases (m := 18) (n := 1) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinSeedBatchSlots low _ (thinSeedBatchSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinSeedBatchTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinSeedBatchTapes,Fin.addCases_right]
    · intro child equal
      have vals := congrArg (fun j : Fin 19 => j.val) equal
      change child.val=18+i.val at vals
      omega

private theorem thinSeedBatchSetLow (low : Fin 18 → ThinSeedBatchWord) (archive : ThinSeedBatchWord)
    (slot : Fin 18) (word : ThinSeedBatchWord) :
    Function.update (thinSeedBatchTapes low archive) (Fin.castAdd 1 slot) word =
      thinSeedBatchTapes (Function.update low slot word) archive := by
  funext port
  refine Fin.addCases (m := 18) (n := 1) ?_ ?_ port
  · intro i
    by_cases same : i=slot
    · subst i
      rw [Function.update_self]
      simp only [thinSeedBatchTapes,Fin.addCases_left,Function.update_self]
    · have apart : Fin.castAdd 1 i ≠ Fin.castAdd 1 slot := (Fin.castAddEmb 1).injective.ne same
      rw [Function.update_of_ne apart]
      simp only [thinSeedBatchTapes,Fin.addCases_left,Function.update_of_ne same]
  · intro i
    have apart : Fin.natAdd 18 i ≠ Fin.castAdd 1 slot := by
      intro equal
      have vals := congrArg (fun j : Fin 19 => j.val) equal
      change 18+i.val=slot.val at vals
      omega
    rw [Function.update_of_ne apart]
    simp only [thinSeedBatchTapes,Fin.addCases_right]

private theorem thinSeedBatchSetArchive (low : Fin 18 → ThinSeedBatchWord) (old new : ThinSeedBatchWord) :
    Function.update (thinSeedBatchTapes low old) 18 new = thinSeedBatchTapes low new := by
  funext port
  refine Fin.addCases (m := 18) (n := 1) ?_ ?_ port
  · intro i
    have apart : Fin.castAdd 1 i ≠ (18 : Fin 19) := by
      intro equal
      have vals := congrArg (fun j : Fin 19 => j.val) equal
      change i.val=18 at vals
      omega
    rw [Function.update_of_ne apart]
    simp only [thinSeedBatchTapes,Fin.addCases_left]
  · intro i
    have only : i=0 := Subsingleton.elim i 0
    subst i
    change Function.update (thinSeedBatchTapes low old) 18 new 18=_
    rw [Function.update_self]
    rfl

private def thinSeedBatchThen {first middle last : ThinSeedBatchHost.Cfg} {x y : ℕ}
    (before : ThinSeedBatchRun first middle x) (after : ThinSeedBatchRun middle last y) : ThinSeedBatchRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinSeedBatchSingle {first last : ThinSeedBatchHost.Cfg} (step : ThinSeedBatchHost.step first = some last) :
    ThinSeedBatchRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

/-- An empty queue leaves the archive and saved count as they were. -/
def steinerUnaryThinSeedResiduesMachine_empty (m : ℕ) (archive : ThinSeedBatchWord) :
    ThinSeedBatchRun (steinerUnaryThinSeedResiduesStart m [] archive)
      (steinerUnaryThinSeedResiduesHalted m [] archive) 1 := thinSeedBatchSingle rfl

private def thinSeedBatchOpen (bits : List Bool) (m : ℕ) (tail archive : ThinSeedBatchWord) :
    let tape := bits.map thinSeedBatchBit++thinSeedBatchMark::tail
    ThinSeedBatchRun (steinerUnaryThinSeedResiduesStart m tape archive)
      (thinSeedBatchCfg (some thinSeedBatchEntry) (thinSeedBatchBase m tape archive)) 1 := by
  dsimp only
  cases bits <;> exact thinSeedBatchSingle rfl

private noncomputable def thinSeedBatchDecode (bits : List Bool) (m : ℕ) (tail archive : ThinSeedBatchWord)
    (hasArcs : 0<m) (width : bits.length=thinModuloWidth m) :
    let tape := bits.map thinSeedBatchBit++thinSeedBatchMark::tail
    let value := binaryWordValue bits.reverse
    ThinSeedBatchRun (thinSeedBatchCfg (some thinSeedBatchEntry) (thinSeedBatchBase m tape archive))
      (thinSeedBatchCfg (some .emit) (thinSeedBatchTapes (steinerUnaryThinSeedBlockResidueHalted value m tail).stk archive))
      (80*m^2+22*m+5*thinModuloWidth m+39) := by
  intro tape value
  let initial := steinerUnaryThinSeedBlockResidueStart bits m tail
  let result := steinerUnaryThinSeedBlockResidueHalted value m tail
  let extra := thinSeedBatchTapes (fun _ => []) archive
  have mounted := StackIndexEmbedding.mountedReturn_run thinSeedBatchSlots thinSeedBatchTag .emit extra
    (base := ThinSeedBatchWorker.m) (host := thinSeedBatchProgram) (fun _ => rfl)
    (steinerUnaryThinSeedBlockResidueMachine_fair bits m tail hasArcs width)
  change ThinSeedBatchRun
    (thinSeedBatchCfg (some thinSeedBatchEntry)
      (StackIndexEmbedding.tapesAt thinSeedBatchSlots (fun i => (initial.stk i).map id) extra))
    (thinSeedBatchCfg (some .emit)
      (StackIndexEmbedding.tapesAt thinSeedBatchSlots (fun i => (result.stk i).map id) extra)) _ at mounted
  simp only [List.map_id,extra,thinSeedBatchMounted] at mounted
  exact mounted

private theorem thinSeedBatchLiveTapes (value m : ℕ) (tail archive : ThinSeedBatchWord) :
    thinSeedBatchTapes (steinerUnaryThinSeedBlockResidueHalted value m tail).stk archive =
      Function.update (Function.update (thinSeedBatchBase m tail archive) 13 (thinSeedBatchQuotient value m))
        15 (thinSeedBatchRank value m) := by
  rw [steinerUnaryThinSeedBlockResidueHalted_tapes,← thinSeedBatchSetLow,← thinSeedBatchSetLow]
  rfl

private theorem thinSeedBatchEmission (value m : ℕ) (tail old : ThinSeedBatchWord) :
    thinSeedBatchEmitter.afterTapes (thinSeedBatchRank value m) []
      (thinSeedBatchTapes (steinerUnaryThinSeedBlockResidueHalted value m tail).stk old) =
      Function.update (thinSeedBatchBase m tail (thinSeedBatchAppend value m old)) 13 (thinSeedBatchQuotient value m) := by
  rw [thinSeedBatchLiveTapes]
  let low := (steinerUnaryThinSeedBlockResidueReady m tail).stk
  let q := thinSeedBatchQuotient value m
  let rank := thinSeedBatchRank value m
  let base := thinSeedBatchTapes low old
  have atArchive : Function.update (Function.update base 13 q) 15 rank 18=old := by
    rw [Function.update_of_ne (by decide : (18 : Fin 19)≠15),Function.update_of_ne (by decide : (18 : Fin 19)≠13)]
    rfl
  change Function.update (Function.update (Function.update (Function.update base 13 q) 15 rank) 18
    ([thinSeedBatchMark]++rank.reverse++Function.update (Function.update base 13 q) 15 rank 18)) 15 [] =
    Function.update (thinSeedBatchTapes low (thinSeedBatchAppend value m old)) 13 q
  rw [atArchive]
  change Function.update (Function.update (Function.update (Function.update base 13 q) 15 rank) 18
    (thinSeedBatchAppend value m old)) 15 [] = _
  rw [Function.update_comm (by decide : (15 : Fin 19)≠18),Function.update_idem]
  have rankBlank : Function.update (Function.update base 13 q) 15 [] = Function.update base 13 q := by
    have blank : Function.update base 13 q 15=[] := by
      rw [Function.update_of_ne (by decide : (15 : Fin 19)≠13)]
      rfl
    rw [← blank,Function.update_eq_self]
  rw [Function.update_comm (by decide : (18 : Fin 19)≠15),rankBlank,
    Function.update_comm (by decide : (13 : Fin 19)≠18),thinSeedBatchSetArchive]

private def thinSeedBatchEmit (value m : ℕ) (tail archive : ThinSeedBatchWord) :
    ThinSeedBatchRun (thinSeedBatchCfg (some .emit)
      (thinSeedBatchTapes (steinerUnaryThinSeedBlockResidueHalted value m tail).stk archive))
      (thinSeedBatchCfg (some .clear)
        (Function.update (thinSeedBatchBase m tail (thinSeedBatchAppend value m archive)) 13 (thinSeedBatchQuotient value m)))
      ((value%m).bits.length+1) := by
  let tapes := thinSeedBatchTapes (steinerUnaryThinSeedBlockResidueHalted value m tail).stk archive
  have shape : tapes thinSeedBatchEmitter.source = thinSeedBatchRank value m := by
    change tapes 15 = _
    rw [show tapes = _ from thinSeedBatchLiveTapes value m tail archive,Function.update_self]
  have run := thinSeedBatchEmitter.runAll (host := thinSeedBatchProgram) rfl (thinSeedBatchRank value m) tapes shape rfl
  change ThinSeedBatchRun (thinSeedBatchCfg (some .emit) tapes)
    (thinSeedBatchCfg (some .clear) (thinSeedBatchEmitter.afterTapes (thinSeedBatchRank value m) [] tapes)) _ at run
  rw [show thinSeedBatchEmitter.afterTapes (thinSeedBatchRank value m) [] tapes = _ from thinSeedBatchEmission value m tail archive] at run
  simpa only [thinSeedBatchRank,List.length_map] using run

private def thinSeedBatchClear (tapes : ThinSeedBatchPort → ThinSeedBatchWord) (q : ℕ) :
    ThinSeedBatchRun (thinSeedBatchCfg (some .clear)
      (Function.update tapes 13 (List.replicate q (thinSeedBatchBit true))))
      (thinSeedBatchCfg (some .next) (Function.update tapes 13 [])) (q+1) := by
  induction q with
  | zero =>
    apply thinSeedBatchSingle
    change some (TM2.stepAux (thinSeedBatchProgram .clear) thinSeedBatchInitial (Function.update tapes 13 [])) = _
    simp only [thinSeedBatchProgram,TM2.stepAux,Function.update_self,List.head?_nil,List.tail_nil,Function.update_idem]
    rfl
  | succ q ih =>
    have one : ThinSeedBatchRun
        (thinSeedBatchCfg (some .clear) (Function.update tapes 13 (List.replicate (q+1) (thinSeedBatchBit true))))
        (thinSeedBatchCfg (some .clear) (Function.update tapes 13 (List.replicate q (thinSeedBatchBit true)))) 1 := by
      apply thinSeedBatchSingle
      change some (TM2.stepAux (thinSeedBatchProgram .clear) thinSeedBatchInitial _) = _
      simp only [thinSeedBatchProgram,TM2.stepAux,Function.update_self,List.replicate_succ,List.head?_cons,List.tail_cons,
        Function.update_idem]
      rfl
    simpa only [Nat.succ_eq_add_one,Nat.add_left_comm] using thinSeedBatchThen one ih

private def thinSeedBatchClearRun (value m : ℕ) (tail archive : ThinSeedBatchWord) :
    let new := thinSeedBatchAppend value m archive
    ThinSeedBatchRun (thinSeedBatchCfg (some .clear)
      (Function.update (thinSeedBatchBase m tail new) 13 (thinSeedBatchQuotient value m)))
      (steinerUnaryThinSeedResiduesStart m tail new) (value/m+1) := by
  intro new
  have run := thinSeedBatchClear (thinSeedBatchBase m tail new) (value/m)
  have empty : thinSeedBatchBase m tail new 13=[] := rfl
  rw [show Function.update (thinSeedBatchBase m tail new) 13 [] = thinSeedBatchBase m tail new by
    rw [← empty,Function.update_eq_self]] at run
  exact run

private noncomputable def thinSeedBatchRow (bits : List Bool) (m : ℕ) (tail archive : ThinSeedBatchWord)
    (hasArcs : 0<m) (width : bits.length=thinModuloWidth m) :
    let value := binaryWordValue bits.reverse
    ThinSeedBatchRun (steinerUnaryThinSeedResiduesStart m (bits.map thinSeedBatchBit++thinSeedBatchMark::tail) archive)
      (steinerUnaryThinSeedResiduesStart m tail (thinSeedBatchAppend value m archive))
      (84*m^2+23*m+5*thinModuloWidth m+42) := by
  intro value
  have opened := thinSeedBatchOpen bits m tail archive
  have decoded := thinSeedBatchDecode bits m tail archive hasArcs width
  have emitted := thinSeedBatchEmit value m tail archive
  have cleared := thinSeedBatchClearRun value m tail archive
  have run := thinSeedBatchThen (thinSeedBatchThen (thinSeedBatchThen opened decoded) emitted) cleared
  have valueBound : value<4*m^2 := by
    have digits := binaryWordValue_lt_pow bits.reverse
    rw [List.length_reverse,width] at digits
    exact digits.trans_le (thinModuloWidth_supply hasArcs).2
  have quotient := Nat.div_le_self value m
  have residue := Nat.mod_lt value hasArcs
  have residueWidth : (value%m).bits.length≤value%m := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

/-- All complete blocks are decoded with one bounded pass, preserving the divisor and the suffix. -/
noncomputable def steinerUnaryThinSeedResiduesMachine_run (m : ℕ) (blocks : List (List Bool))
    (tail archive : ThinSeedBatchWord) (valid : ∀ bits ∈ blocks, 0<m ∧ bits.length=thinModuloWidth m) :
    ThinSeedBatchRun (steinerUnaryThinSeedResiduesStart m (encodeSteinerThinSeedResidueQueue blocks tail) archive)
      (steinerUnaryThinSeedResiduesHalted m (thinSeedBatchEnd::tail) (steinerThinSeedResidueArchive m blocks archive))
      (blocks.length*(84*m^2+23*m+5*thinModuloWidth m+42)+1) := by
  induction blocks generalizing archive with
  | nil =>
    simpa only [encodeSteinerThinSeedResidueQueue,steinerThinSeedResidueArchive,List.flatMap_nil,List.nil_append,
      List.foldl_nil,List.length_nil,Nat.zero_mul,Nat.zero_add] using
      (thinSeedBatchSingle (first := steinerUnaryThinSeedResiduesStart m (thinSeedBatchEnd::tail) archive)
        (last := steinerUnaryThinSeedResiduesHalted m (thinSeedBatchEnd::tail) archive) rfl)
  | cons bits rest ih =>
    obtain ⟨positive,width⟩ := valid bits List.mem_cons_self
    have one := thinSeedBatchRow bits m (encodeSteinerThinSeedResidueQueue rest tail) archive positive width
    have more := ih (thinSeedBatchAppend (binaryWordValue bits.reverse) m archive)
      (fun word present => valid word (List.mem_cons_of_mem bits present))
    have run := thinSeedBatchThen one more
    simpa only [encodeSteinerThinSeedResidueQueue,List.flatMap_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,
      steinerThinSeedResidueArchive,List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_assoc,
      Nat.add_left_comm] using run

/-- The full fair array returns its exact ranks in reverse tape order with a cubic allowance. -/
noncomputable def steinerUnaryThinSeedResiduesMachine_fair (m : ℕ) (rows : List (Fin (thinModuloWidth m) → Bool))
    (tail : List Bool) (archive : ThinSeedBatchWord) (count : rows.length=m) :
    let ranks := rows.map (fun bits => (uniformBitsEquiv (thinModuloWidth m) bits).val%m)
    ThinSeedBatchRun (steinerUnaryThinSeedResiduesStart m
      (encodeSteinerSeedWordRows (thinModuloWidth m) (rows.map (uniformBitsEquiv (thinModuloWidth m))) tail) archive)
      (steinerUnaryThinSeedResiduesHalted m (thinSeedBatchEnd::tail.map thinSeedBatchBit)
        ((encodeSteinerThinSeedRanks ranks).reverse++archive))
      (84*m^3+33*m^2+42*m+1) := by
  have run := steinerUnaryThinSeedResiduesMachine_run m (rows.map List.ofFn) (tail.map thinSeedBatchBit) archive (by
    intro bits present
    obtain ⟨word,member,rfl⟩ := List.mem_map.mp present
    exact ⟨by rw [← count]; exact List.length_pos_of_mem member,List.length_ofFn⟩)
  rw [steinerThinSeedResidueArchive_reverse,List.length_map,count] at run
  simp only [List.map_map,Function.comp_def,binaryWordValue_reverse_uniformBits] at run
  rw [encodeSteinerThinSeedResidueQueue_framed]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have volume := Nat.mul_le_mul_left 5 (thinModuloBudget_polynomial m)
  calc
    m*(84*m^2+23*m+5*thinModuloWidth m+42)+1 = 84*m^3+23*m^2+5*(m*thinModuloWidth m)+42*m+1 := by ring
    _ ≤ 84*m^3+33*m^2+42*m+1 := by omega

end OnlineReachabilityPreservers
