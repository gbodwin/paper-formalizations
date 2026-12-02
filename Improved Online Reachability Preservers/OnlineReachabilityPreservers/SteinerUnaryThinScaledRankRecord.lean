import OnlineReachabilityPreservers.SteinerUnaryThinScaledRank
import OnlineReachabilityPreservers.SteinerSeedWordValues

/-! Re-encode one marked rank in the native service archive format. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinScaleRecordScalar := steinerUnaryThinScaledRankMachine
private abbrev ThinScaleRecordSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinScaleRecordWord := List ThinScaleRecordSymbol
private abbrev ThinScaleRecordPort := Fin 13

private instance : Fintype ThinScaleRecordScalar.Λ := ThinScaleRecordScalar.ΛFin
private instance : Fintype ThinScaleRecordScalar.σ := ThinScaleRecordScalar.σFin

private inductive ThinScaleRecordLabel where
  | read
  | restore
  | scale (state : ThinScaleRecordScalar.Λ)
  | emit
  deriving Fintype

private abbrev ThinScaleRecordRegister := Option ThinScaleRecordSymbol × ThinScaleRecordScalar.σ
private abbrev ThinScaleRecordCode :=
  StackMachineTag.Program ThinScaleRecordPort ThinScaleRecordSymbol ThinScaleRecordLabel ThinScaleRecordRegister

private def thinScaleRecordInitial : ThinScaleRecordRegister := (none,ThinScaleRecordScalar.initialState)
private def thinScaleRecordRemember (word : Option ThinScaleRecordSymbol) : ThinScaleRecordRegister :=
  (word,ThinScaleRecordScalar.initialState)

private def thinScaleRecordSlots : Fin 10 ↪ ThinScaleRecordPort := Fin.castAddEmb 3
private def thinScaleRecordEntry : ThinScaleRecordLabel := .scale ThinScaleRecordScalar.main
private def thinScaleRecordMark : ThinScaleRecordSymbol := Sum.inl ()
private def thinScaleRecordBit (b : Bool) : ThinScaleRecordSymbol := steinerGraphSeedWordSymbol (some b)
private def thinScaleRecordBits (word : List Bool) : ThinScaleRecordWord := word.map thinScaleRecordBit
private def thinScaleRecordTallies (m : ℕ) : ThinScaleRecordWord := List.replicate m (thinScaleRecordBit true)

private def thinScaleRecordReadSymbol : ThinScaleRecordSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr value)) => some value
  | _ => none

private def thinScaleRecordTag :
    StackMachineTag (Option Bool) ThinScaleRecordSymbol ThinScaleRecordScalar.Λ ThinScaleRecordLabel
      ThinScaleRecordScalar.σ ThinScaleRecordRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := thinScaleRecordReadSymbol
  writeRegister := fun value => (none,value)
  readRegister := Prod.snd
  writeLabel := .scale
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinScaleRecordTransfer (source target : ThinScaleRecordPort) (apart : source≠target)
    (delimiter : Option ThinScaleRecordSymbol) (insert : ThinScaleRecordWord)
    (again : ThinScaleRecordLabel) (after : Option ThinScaleRecordLabel) :
    StackPrefixMove ThinScaleRecordPort ThinScaleRecordSymbol ThinScaleRecordLabel ThinScaleRecordRegister where
  source := source
  destination := target
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := thinScaleRecordInitial
  record := thinScaleRecordRemember
  read := Prod.fst
  read_record _ := rfl

private def thinScaleRecordRead :=
  thinScaleRecordTransfer 10 12 (by decide) (some thinScaleRecordMark) [] .read (some .restore)
private def thinScaleRecordRestore :=
  thinScaleRecordTransfer 12 0 (by decide) none [] .restore (some thinScaleRecordEntry)
private def thinScaleRecordEmit :=
  thinScaleRecordTransfer 6 11 (by decide) none [thinScaleRecordMark] .emit none

private def thinScaleRecordProgram : ThinScaleRecordLabel → ThinScaleRecordCode
  | .read => thinScaleRecordRead.code
  | .restore => thinScaleRecordRestore.code
  | .scale state => StackIndexEmbedding.statement thinScaleRecordSlots
      (thinScaleRecordTag.returningStatement .emit (ThinScaleRecordScalar.m state))
  | .emit => thinScaleRecordEmit.code

/-- Consume one marked low-first rank, then prepend the reversed scaled rank record to the archive. -/
abbrev steinerUnaryThinScaledRankRecordMachine : FinTM2 where
  K := ThinScaleRecordPort
  k₀ := 10
  k₁ := 11
  Γ _ := ThinScaleRecordSymbol
  Λ := ThinScaleRecordLabel
  σ := ThinScaleRecordRegister
  main := .read
  initialState := thinScaleRecordInitial
  m := thinScaleRecordProgram

private abbrev ThinScaleRecordHost := steinerUnaryThinScaledRankRecordMachine
private abbrev ThinScaleRecordRun (first last : ThinScaleRecordHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinScaleRecordHost.step first (some last) time

private def thinScaleRecordTapes (low : Fin 10 → ThinScaleRecordWord) (queue archive scratch : ThinScaleRecordWord)
    (slot : ThinScaleRecordPort) : ThinScaleRecordWord :=
  Fin.addCases (m := 10) (n := 3) (motive := fun _ => ThinScaleRecordWord) low ![queue,archive,scratch] slot

private def thinScaleRecordLow (A B : ℕ) (input output : ThinScaleRecordWord) : Fin 10 → ThinScaleRecordWord :=
  ![input,[],[],[],[],[],output,thinScaleRecordTallies A,thinScaleRecordTallies B,[]]

private def thinScaleRecordCfg (phase : Option ThinScaleRecordLabel) (A B : ℕ)
    (input output queue archive scratch : ThinScaleRecordWord) : ThinScaleRecordHost.Cfg :=
  ⟨phase,thinScaleRecordInitial,thinScaleRecordTapes (thinScaleRecordLow A B input output) queue archive scratch⟩

/-- At a record boundary the two factors, the unread queue and the archive are live. -/
def steinerUnaryThinScaledRankRecordReady (A B : ℕ) (queue archive : ThinScaleRecordWord) : ThinScaleRecordHost.Cfg :=
  thinScaleRecordCfg (some .read) A B [] [] queue archive []

/-- The marked rank is at the head of the input queue. -/
def steinerUnaryThinScaledRankRecordStart (word : List Bool) (A B : ℕ) (tail archive : ThinScaleRecordWord) :
    ThinScaleRecordHost.Cfg :=
  steinerUnaryThinScaledRankRecordReady A B (thinScaleRecordBits word++thinScaleRecordMark::tail) archive

/-- Append the new rank and its service marker in reverse tape order. -/
def steinerThinScaledRankRecordAppend (rank : ℕ) (archive : ThinScaleRecordWord) : ThinScaleRecordWord :=
  thinScaleRecordMark :: (thinScaleRecordBits rank.bits).reverse++archive

def steinerUnaryThinScaledRankRecordHalted (rank A B : ℕ) (tail archive : ThinScaleRecordWord) :
    ThinScaleRecordHost.Cfg :=
  thinScaleRecordCfg none A B [] [] tail (steinerThinScaledRankRecordAppend (B*rank/A) archive) []

theorem steinerUnaryThinScaledRankRecordHalted_tapes (rank A B : ℕ) (tail archive : ThinScaleRecordWord) :
    (steinerUnaryThinScaledRankRecordHalted rank A B tail archive).stk =
      (steinerUnaryThinScaledRankRecordReady A B tail (steinerThinScaledRankRecordAppend (B*rank/A) archive)).stk := rfl

private def thinScaleRecordThen {first middle last : ThinScaleRecordHost.Cfg} {x y : ℕ}
    (before : ThinScaleRecordRun first middle x) (after : ThinScaleRecordRun middle last y) : ThinScaleRecordRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinScaleRecordExtract (word : List Bool) (A B : ℕ) (tail archive : ThinScaleRecordWord) :
    ThinScaleRecordRun (steinerUnaryThinScaledRankRecordStart word A B tail archive)
      (thinScaleRecordCfg (some thinScaleRecordEntry) A B (thinScaleRecordBits word) [] tail archive []) (2*word.length+2) := by
  let bits := thinScaleRecordBits word
  let first := steinerUnaryThinScaledRankRecordStart word A B tail archive
  let second := thinScaleRecordCfg (some .restore) A B [] [] tail archive bits.reverse
  let last := thinScaleRecordCfg (some thinScaleRecordEntry) A B bits [] tail archive []
  have allowed (v : ThinScaleRecordSymbol) (inside : v∈bits) : thinScaleRecordRead.accept (some v)=true := by
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp inside
    cases bit <;> rfl
  have read := thinScaleRecordRead.run (host := thinScaleRecordProgram) rfl bits (thinScaleRecordMark::tail)
    first.stk rfl allowed rfl
  have readChart : thinScaleRecordRead.afterTapes bits (thinScaleRecordMark::tail) first.stk=second.stk := by
    change Function.update (Function.update first.stk 12 ([]++bits.reverse++first.stk 12)) 10
      (thinScaleRecordMark::tail).tail=second.stk
    rw [show first.stk 12=[] from rfl,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  rw [readChart] at read
  have restored := thinScaleRecordRestore.runAll (host := thinScaleRecordProgram) rfl bits.reverse second.stk rfl rfl
  have restoreChart : thinScaleRecordRestore.afterTapes bits.reverse [] second.stk=last.stk := by
    unfold StackPrefixMove.afterTapes
    rw [List.reverse_reverse]
    funext slot
    fin_cases slot <;> try rfl
    change bits++[]=bits
    rw [List.append_nil]
  rw [restoreChart,List.length_reverse] at restored
  have readExact : ThinScaleRecordRun first second (bits.length+1) := read
  have restoredExact : ThinScaleRecordRun second last (bits.length+1) := restored
  have both := thinScaleRecordThen readExact restoredExact
  rw [show bits.length=word.length from List.length_map _] at both
  rw [show (word.length+1)+(word.length+1)=2*word.length+2 by omega] at both
  exact both

private theorem thinScaleRecordPlaced (low : Fin 10 → ThinScaleRecordWord) (tail archive : ThinScaleRecordWord) :
    StackIndexEmbedding.tapesAt thinScaleRecordSlots low (thinScaleRecordTapes (fun _ => []) tail archive []) =
      thinScaleRecordTapes low tail archive [] := by
  funext port
  refine Fin.addCases (m := 10) (n := 3) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinScaleRecordSlots low _ (thinScaleRecordSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinScaleRecordTapes,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinScaleRecordTapes,Fin.addCases_right]
    · intro i same
      have values := congrArg (fun k : Fin 13 => k.val) same
      change i.val=10+j.val at values
      omega

private theorem thinScaleRecordInput (word : List Bool) (A B : ℕ) :
    (fun i => ((steinerUnaryThinScaledRankStart word A B).stk i).map steinerGraphSeedWordSymbol) =
      thinScaleRecordLow A B (thinScaleRecordBits word) [] := by
  funext slot
  fin_cases slot <;> try rfl
  · change (word.map some).map steinerGraphSeedWordSymbol=_
    rw [List.map_map]
    rfl
  · change (List.replicate A (some true)).map steinerGraphSeedWordSymbol=_
    rw [List.map_replicate]
    rfl
  · change (List.replicate B (some true)).map steinerGraphSeedWordSymbol=_
    rw [List.map_replicate]
    rfl

private theorem thinScaleRecordOutput (rank A B : ℕ) :
    (fun i => ((steinerUnaryThinScaledRankHalted rank A B).stk i).map steinerGraphSeedWordSymbol) =
      thinScaleRecordLow A B [] (thinScaleRecordBits (B*rank/A).bits) := by
  funext slot
  fin_cases slot <;> try rfl
  · change ((B*rank/A).bits.map some).map steinerGraphSeedWordSymbol=_
    rw [List.map_map]
    rfl
  · change (List.replicate A (some true)).map steinerGraphSeedWordSymbol=_
    rw [List.map_replicate]
    rfl
  · change (List.replicate B (some true)).map steinerGraphSeedWordSymbol=_
    rw [List.map_replicate]
    rfl

private noncomputable def thinScaleRecordScale (word : List Bool) (A B : ℕ)
    (tail archive : ThinScaleRecordWord) (clock : ℕ)
    (child : EvalsToInTime ThinScaleRecordScalar.step (steinerUnaryThinScaledRankStart word A B)
      (some (steinerUnaryThinScaledRankHalted (binaryWordValue word) A B)) clock) :
    ThinScaleRecordRun (thinScaleRecordCfg (some thinScaleRecordEntry) A B (thinScaleRecordBits word) [] tail archive [])
      (thinScaleRecordCfg (some .emit) A B [] (thinScaleRecordBits (B*binaryWordValue word/A).bits) tail archive []) clock := by
  let extra := thinScaleRecordTapes (fun _ => []) tail archive []
  have run := StackIndexEmbedding.mountedReturn_run thinScaleRecordSlots thinScaleRecordTag .emit extra
    (base := ThinScaleRecordScalar.m) (host := thinScaleRecordProgram) (fun _ => rfl) child
  change ThinScaleRecordRun
    ⟨some thinScaleRecordEntry,thinScaleRecordInitial,StackIndexEmbedding.tapesAt thinScaleRecordSlots
      (fun i => ((steinerUnaryThinScaledRankStart word A B).stk i).map steinerGraphSeedWordSymbol) extra⟩
    ⟨some .emit,thinScaleRecordInitial,StackIndexEmbedding.tapesAt thinScaleRecordSlots
      (fun i => ((steinerUnaryThinScaledRankHalted (binaryWordValue word) A B).stk i).map steinerGraphSeedWordSymbol) extra⟩ clock at run
  rw [thinScaleRecordInput,thinScaleRecordOutput] at run
  simp only [extra,thinScaleRecordPlaced] at run
  exact run

private def thinScaleRecordWrite (rank A B : ℕ) (tail archive : ThinScaleRecordWord) :
    let q := B*rank/A
    ThinScaleRecordRun (thinScaleRecordCfg (some .emit) A B [] (thinScaleRecordBits q.bits) tail archive [])
      (steinerUnaryThinScaledRankRecordHalted rank A B tail archive) (q.bits.length+1) := by
  intro q
  let initial := thinScaleRecordCfg (some .emit) A B [] (thinScaleRecordBits q.bits) tail archive []
  let final := steinerUnaryThinScaledRankRecordHalted rank A B tail archive
  have run := thinScaleRecordEmit.runAll (host := thinScaleRecordProgram) rfl (thinScaleRecordBits q.bits) initial.stk rfl rfl
  have chart : thinScaleRecordEmit.afterTapes (thinScaleRecordBits q.bits) [] initial.stk=final.stk := by
    funext slot
    fin_cases slot <;> rfl
  rw [chart,show (thinScaleRecordBits q.bits).length=q.bits.length from List.length_map _] at run
  exact run

/-- Read one marked rank, use the scalar native quotient, and return the exact revised archive and untouched suffix. -/
noncomputable def steinerUnaryThinScaledRankRecordMachine_run (word : List Bool) (A B : ℕ)
    (tail archive : ThinScaleRecordWord) :
    let r := binaryWordValue word
    let q := B*r/A
    ThinScaleRecordRun (steinerUnaryThinScaledRankRecordStart word A B tail archive)
      (steinerUnaryThinScaledRankRecordHalted r A B tail archive)
      (6*word.length+8*(B*r)+8*r+4*B+8*A+4*q+q.bits.length+35) := by
  intro r q
  have first := thinScaleRecordExtract word A B tail archive
  have scaled := thinScaleRecordScale word A B tail archive _ (steinerUnaryThinScaledRankMachine_run word A B)
  have last := thinScaleRecordWrite r A B tail archive
  have run := thinScaleRecordThen (thinScaleRecordThen first scaled) last
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  dsimp only [q,r]
  omega

/-- Charge the complete record to the bounded rank and factors without scanning the unread words. -/
noncomputable def steinerUnaryThinScaledRankRecordMachine_bounded (word : List Bool) (A B rankBound factorBound : ℕ)
    (tail archive : ThinScaleRecordWord) (rankFits : binaryWordValue word≤rankBound)
    (denominatorFits : A≤factorBound) (numeratorFits : B≤factorBound) :
    ThinScaleRecordRun (steinerUnaryThinScaledRankRecordStart word A B tail archive)
      (steinerUnaryThinScaledRankRecordHalted (binaryWordValue word) A B tail archive)
      (6*word.length+13*(factorBound*rankBound)+8*rankBound+12*factorBound+35) := by
  let r := binaryWordValue word
  let q := B*r/A
  have first := thinScaleRecordExtract word A B tail archive
  have scaled := thinScaleRecordScale word A B tail archive _
    (steinerUnaryThinScaledRankMachine_bounded word A B rankBound factorBound rankFits denominatorFits numeratorFits)
  have last := thinScaleRecordWrite r A B tail archive
  have run := thinScaleRecordThen (thinScaleRecordThen first scaled) last
  have quotient : q≤factorBound*rankBound :=
    (Nat.div_le_self (B*r) A).trans (Nat.mul_le_mul numeratorFits rankFits)
  have width : q.bits.length≤q := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by dsimp only [q,r] at width quotient ⊢; omega)⟩

end OnlineReachabilityPreservers
