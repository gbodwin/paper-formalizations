import OnlineReachabilityPreservers.SteinerFixedSeedWordsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinModuloWidth

/-! Build the fixed seed reader's headers from the retained native arc count and width. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinSeedMeasure := steinerUnaryThinModuloWidthMachine
private abbrev ThinSeedRead := steinerFixedSeedWordsMachine
private abbrev ThinSeedPorts := Fin 7
private abbrev ThinSeedSymbol := SteinerSeedWordsSymbol
private abbrev ThinSeedWord := List ThinSeedSymbol

private instance : Fintype ThinSeedMeasure.Λ := ThinSeedMeasure.ΛFin
private instance : Fintype ThinSeedRead.Λ := ThinSeedRead.ΛFin

private inductive ThinSeedHeader where
  | width | count
  deriving DecidableEq

private instance : Fintype ThinSeedHeader where
  elems := {.width,.count}
  complete header := by cases header <;> decide

private inductive ThinSeedLabel where
  | measure (state : ThinSeedMeasure.Λ)
  | mark (header : ThinSeedHeader)
  | copy (header : ThinSeedHeader)
  | restore (header : ThinSeedHeader)
  | tally (header : ThinSeedHeader)
  | read (state : ThinSeedRead.Λ)
  | finish
  deriving Fintype

private abbrev ThinSeedRegister := Option ThinSeedSymbol
private abbrev ThinSeedCode := StackMachineTag.Program ThinSeedPorts ThinSeedSymbol ThinSeedLabel ThinSeedRegister

private def thinSeedHeaderEnd : ThinSeedSymbol := Sum.inl true
private def thinSeedHeaderMark : ThinSeedSymbol := Sum.inr none
private def thinSeedData (bit : Bool) : ThinSeedSymbol := Sum.inr (some bit)
private def thinSeedTallies (m : ℕ) : ThinSeedWord := List.replicate m (thinSeedData true)

private def thinSeedMeasureSlots : Fin 6 ↪ ThinSeedPorts := Fin.castAddEmb 1
private def thinSeedReadSlots : Fin 5 ↪ ThinSeedPorts := ⟨![6,1,2,3,4],by decide⟩
private def thinSeedReadEntry : ThinSeedLabel := .read ThinSeedRead.main

private def thinSeedAfterHeader : ThinSeedHeader → ThinSeedLabel
  | .width => .mark .count
  | .count => thinSeedReadEntry

private def thinSeedSource : ThinSeedHeader → ThinSeedPorts
  | .width => 5
  | .count => 0

private def thinSeedQuantity (m width : ℕ) : ThinSeedHeader → ℕ
  | .width => width
  | .count => m

private def thinSeedCopy (header : ThinSeedHeader) :
    StackWordCopy ThinSeedPorts ThinSeedSymbol ThinSeedLabel ThinSeedRegister where
  source := thinSeedSource header
  scratch := 1
  destination := 2
  source_scratch := by cases header <;> decide
  source_destination := by cases header <;> decide
  scratch_destination := by decide
  scan := .copy header
  restore := .restore header
  after := some (.tally header)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinSeedDecodeOption : ThinSeedSymbol → Option (Option Bool)
  | .inl _ => none
  | .inr value => some value

private def thinSeedMeasureTag :
    StackMachineTag (Option Bool) ThinSeedSymbol ThinSeedMeasure.Λ ThinSeedLabel (Option (Option Bool)) ThinSeedRegister where
  writeSymbol := Sum.inr
  readSymbol := thinSeedDecodeOption
  writeRegister := fun state => state.map Sum.inr
  readRegister := fun state => state.bind thinSeedDecodeOption
  writeLabel := .measure
  read_written_symbol _ := rfl
  read_written_register state := by cases state <;> rfl

private def thinSeedReaderTag :
    StackMachineTag ThinSeedSymbol ThinSeedSymbol ThinSeedRead.Λ ThinSeedLabel ThinSeedRegister ThinSeedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .read
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinSeedProgram : ThinSeedLabel → ThinSeedCode
  | .measure state => StackIndexEmbedding.statement thinSeedMeasureSlots
      (thinSeedMeasureTag.returningStatement (.mark .width) (ThinSeedMeasure.m state))
  | .mark header => push 6 (fun _ => thinSeedHeaderEnd) (goto fun _ => .copy header)
  | .copy header => (thinSeedCopy header).scanCode
  | .restore header => (thinSeedCopy header).restorePart.code
  | .tally header => pop 2 (fun _ token => token) <|
      branch Option.isSome
        (push 6 (fun _ => thinSeedHeaderMark) (load (fun _ => none) (goto fun _ => .tally header)))
        (load (fun _ => none) (goto fun _ => thinSeedAfterHeader header))
  | .read state => StackIndexEmbedding.statement thinSeedReadSlots
      (thinSeedReaderTag.returningStatement .finish (ThinSeedRead.m state))
  | .finish => halt

/-- Measure the fixed width, frame the raw bits and run the existing complete-block reader. -/
abbrev steinerUnaryThinSeedWordFrameMachine : FinTM2 where
  K := ThinSeedPorts
  k₀ := 6
  k₁ := 6
  Γ _ := ThinSeedSymbol
  Λ := ThinSeedLabel
  σ := ThinSeedRegister
  main := .measure ThinSeedMeasure.main
  initialState := none
  m := thinSeedProgram

private abbrev ThinSeedHost := steinerUnaryThinSeedWordFrameMachine
private abbrev ThinSeedRun (first last : ThinSeedHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinSeedHost.step first (some last) time

private def thinSeedTapes (m width : ℕ) (count payload : ThinSeedWord) : ThinSeedPorts → ThinSeedWord :=
  fun port =>
    if port=0 then thinSeedTallies m
    else if port=2 then count
    else if port=5 then thinSeedTallies width
    else if port=6 then payload
    else []

private def thinSeedCfg (phase : Option ThinSeedLabel) (m width : ℕ) (count payload : ThinSeedWord) : ThinSeedHost.Cfg :=
  ⟨phase,none,thinSeedTapes m width count payload⟩

def steinerUnaryThinSeedWordFrameStart (m : ℕ) (bits : List Bool) : ThinSeedHost.Cfg :=
  thinSeedCfg (some ThinSeedHost.main) m 0 [] (bits.map thinSeedData)

def steinerUnaryThinSeedWordFrameHalted (m width : ℕ) (rows : ThinSeedWord) : ThinSeedHost.Cfg :=
  thinSeedCfg none m width [] rows

private def thinSeedThen {first middle last : ThinSeedHost.Cfg} {x y : ℕ}
    (before : ThinSeedRun first middle x) (after : ThinSeedRun middle last y) : ThinSeedRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinSeedMountedMeasure (m width : ℕ) (payload : ThinSeedWord) :
    StackIndexEmbedding.tapesAt thinSeedMeasureSlots ![thinSeedTallies m,[],[],[],[],thinSeedTallies width]
      (thinSeedTapes m 0 [] payload) = thinSeedTapes m width [] payload := by
  funext port
  refine Fin.lastCases ?_ ?_ port
  · have outside (i : Fin 6) : thinSeedMeasureSlots i ≠ Fin.last 6 := by
      intro eq
      have h := congrArg Fin.val eq
      change i.val=6 at h
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    rfl
  · intro i
    change StackIndexEmbedding.tapesAt thinSeedMeasureSlots _ _ (thinSeedMeasureSlots i) = _
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl

private noncomputable def thinSeedMeasureRun (m : ℕ) (bits : List Bool) :
    ThinSeedRun (steinerUnaryThinSeedWordFrameStart m bits)
      (thinSeedCfg (some (.mark .width)) m (thinModuloWidth m) [] (bits.map thinSeedData)) (7*m+6) := by
  let width := thinModuloWidth m
  let payload := bits.map thinSeedData
  let base := thinSeedTapes m 0 [] payload
  have run := steinerUnaryThinModuloWidthMachine_run m
  have measured := StackIndexEmbedding.mountedReturn_run thinSeedMeasureSlots thinSeedMeasureTag (.mark .width)
    base (base := ThinSeedMeasure.m) (host := thinSeedProgram) (fun _ => rfl) run
  change ThinSeedRun
    ⟨some ThinSeedHost.main,none,StackIndexEmbedding.tapesAt thinSeedMeasureSlots
      (fun i => ((steinerUnaryThinModuloWidthStart m).stk i).map Sum.inr) base⟩
    ⟨some (.mark .width),none,StackIndexEmbedding.tapesAt thinSeedMeasureSlots
      (fun i => ((steinerUnaryThinModuloWidthHalted m width).stk i).map Sum.inr) base⟩ _ at measured
  have first : (fun i : Fin 6 => ((steinerUnaryThinModuloWidthStart m).stk i).map Sum.inr) =
      ![thinSeedTallies m,[],[],[],[],[]] := by
    funext i
    fin_cases i
    · change (List.replicate m (some true)).map Sum.inr=thinSeedTallies m
      simp only [thinSeedTallies,thinSeedData,List.map_replicate]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have last : (fun i : Fin 6 => ((steinerUnaryThinModuloWidthHalted m width).stk i).map Sum.inr) =
      ![thinSeedTallies m,[],[],[],[],thinSeedTallies width] := by
    funext i
    fin_cases i
    · change (List.replicate m (some true)).map Sum.inr=thinSeedTallies m
      simp only [thinSeedTallies,thinSeedData,List.map_replicate]
    · rfl
    · rfl
    · rfl
    · rfl
    · change (List.replicate width (some true)).map Sum.inr=thinSeedTallies width
      simp only [thinSeedTallies,thinSeedData,List.map_replicate]
  rw [first,last] at measured
  have start := thinSeedMountedMeasure m 0 payload
  change StackIndexEmbedding.tapesAt thinSeedMeasureSlots ![thinSeedTallies m,[],[],[],[],[]] base = _ at start
  rw [start,thinSeedMountedMeasure] at measured
  exact measured

private theorem thinSeedSetPayload (m width : ℕ) (count old new : ThinSeedWord) :
    Function.update (thinSeedTapes m width count old) 6 new=thinSeedTapes m width count new := by
  funext i
  fin_cases i <;> rfl

private theorem thinSeedSetCount (m width : ℕ) (old new payload : ThinSeedWord) :
    Function.update (thinSeedTapes m width old payload) 2 new=thinSeedTapes m width new payload := by
  funext i
  fin_cases i <;> rfl

private def thinSeedMarkRun (header : ThinSeedHeader) (m width : ℕ) (payload : ThinSeedWord) :
    ThinSeedRun (thinSeedCfg (some (.mark header)) m width [] payload)
      (thinSeedCfg (some (.copy header)) m width [] (thinSeedHeaderEnd::payload)) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some ⟨some (.copy header),none,Function.update (thinSeedTapes m width [] payload)
    6 (thinSeedHeaderEnd::payload)⟩ : Option ThinSeedHost.Cfg)=_
  rw [thinSeedSetPayload]
  rfl

private def thinSeedCopyRun (header : ThinSeedHeader) (m width : ℕ) (payload : ThinSeedWord) :
    let quantity := thinSeedQuantity m width header
    ThinSeedRun (thinSeedCfg (some (.copy header)) m width [] payload)
      (thinSeedCfg (some (.tally header)) m width (thinSeedTallies quantity) payload) (2*quantity+2) := by
  intro quantity
  let base := thinSeedTapes m width [] payload
  have source : base (thinSeedSource header) = thinSeedTallies quantity := by cases header <;> rfl
  have copied := (thinSeedCopy header).run (host := thinSeedProgram) rfl rfl (thinSeedTallies quantity) base source rfl
  change ThinSeedRun _ ⟨some (.tally header),none,
    Function.update (thinSeedTapes m width [] payload) 2 ((thinSeedTallies quantity).reverse++[])⟩ _ at copied
  simp only [thinSeedTallies,List.reverse_replicate,List.append_nil,List.length_replicate,thinSeedSetCount] at copied
  exact copied

private def thinSeedTallyOne (header : ThinSeedHeader) (m width count : ℕ) (payload : ThinSeedWord) :
    ThinSeedRun (thinSeedCfg (some (.tally header)) m width (thinSeedTallies (count+1)) payload)
      (thinSeedCfg (some (.tally header)) m width (thinSeedTallies count) (thinSeedHeaderMark::payload)) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let tapes := thinSeedTapes m width (thinSeedTallies (count+1)) payload
  have pending : tapes 2=thinSeedData true::thinSeedTallies count := rfl
  have out : tapes 6=payload := rfl
  change some (TM2.stepAux (thinSeedProgram (.tally header)) none tapes)=_
  simp only [thinSeedProgram,TM2.stepAux,pending,List.head?_cons,List.tail_cons,Option.isSome_some,
    Function.update_of_ne (by decide : (6 : ThinSeedPorts)≠2),out]
  change (some ⟨some (.tally header),none,
    Function.update (Function.update (thinSeedTapes m width (thinSeedTallies (count+1)) payload)
    2 (thinSeedTallies count)) 6 (thinSeedHeaderMark::payload)⟩ : Option ThinSeedHost.Cfg)=_
  rw [thinSeedSetCount,thinSeedSetPayload]
  rfl

private def thinSeedTallyRun (header : ThinSeedHeader) (m width count : ℕ) (payload : ThinSeedWord) :
    ThinSeedRun (thinSeedCfg (some (.tally header)) m width (thinSeedTallies count) payload)
      (thinSeedCfg (some (thinSeedAfterHeader header)) m width []
        (List.replicate count thinSeedHeaderMark++payload)) (count+1) := by
  induction count generalizing payload with
  | zero =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change (some ⟨some (thinSeedAfterHeader header),none,Function.update (thinSeedTapes m width [] payload)
      2 ([] : ThinSeedWord)⟩ : Option ThinSeedHost.Cfg)=_
    rw [thinSeedSetCount]
    rfl
  | succ count ih =>
    have full := thinSeedThen (thinSeedTallyOne header m width count payload) (ih (thinSeedHeaderMark::payload))
    have order : List.replicate count thinSeedHeaderMark++thinSeedHeaderMark::payload =
        List.replicate (count+1) thinSeedHeaderMark++payload := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [order] at full
    simpa only [Nat.add_comm 1 (count+1)] using full

private def thinSeedHeaderRun (header : ThinSeedHeader) (m width : ℕ) (payload : ThinSeedWord) :
    let quantity := thinSeedQuantity m width header
    ThinSeedRun (thinSeedCfg (some (.mark header)) m width [] payload)
      (thinSeedCfg (some (thinSeedAfterHeader header)) m width []
        (List.replicate quantity thinSeedHeaderMark++thinSeedHeaderEnd::payload)) (3*quantity+4) := by
  intro quantity
  let marked := thinSeedHeaderEnd::payload
  have run := thinSeedThen (thinSeedThen (thinSeedMarkRun header m width payload)
    (thinSeedCopyRun header m width marked)) (thinSeedTallyRun header m width quantity marked)
  change ThinSeedRun _ _ (1+(2*quantity+2)+(quantity+1)) at run
  rwa [show 1+(2*quantity+2)+(quantity+1)=3*quantity+4 by omega] at run

private theorem thinSeedMountedRead (m width : ℕ) (word : ThinSeedWord) :
    StackIndexEmbedding.tapesAt thinSeedReadSlots ![word,[],[],[],[]] (thinSeedTapes m width [] []) =
      thinSeedTapes m width [] word := by
  funext port
  by_cases mounted : ∃ k, thinSeedReadSlots k=port
  · obtain ⟨k,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases k <;> rfl
  · have off (k : Fin 5) : thinSeedReadSlots k≠port := fun eq => mounted ⟨k,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    have noWord : port≠6 := fun eq => off 0 (by rw [eq]; rfl)
    simp only [thinSeedTapes,noWord,ite_false]

private noncomputable def thinSeedReadRun (m width : ℕ) (bits : List Bool) :
    ThinSeedRun (thinSeedCfg (some thinSeedReadEntry) m width [] (encodeSteinerFixedSeedWords (m,width,bits)))
      (thinSeedCfg (some .finish) m width [] (steinerFixedSeedWordsAnswer (m,width,bits))) ((3*width+5)*m+4*width+10) := by
  let input := encodeSteinerFixedSeedWords (m,width,bits)
  let output := steinerFixedSeedWordsAnswer (m,width,bits)
  let base := thinSeedTapes m width [] []
  have run := steinerFixedSeedWordsMachine_run (m,width,bits)
  have lifted := StackIndexEmbedding.mountedReturn_run thinSeedReadSlots thinSeedReaderTag .finish
    base (base := ThinSeedRead.m) (host := thinSeedProgram) (fun _ => rfl) run
  change ThinSeedRun
    ⟨some thinSeedReadEntry,none,StackIndexEmbedding.tapesAt thinSeedReadSlots
      (fun i => ((initList ThinSeedRead input).stk i).map id) base⟩
    ⟨some .finish,none,StackIndexEmbedding.tapesAt thinSeedReadSlots
      (fun i => ((haltList ThinSeedRead output).stk i).map id) base⟩ _ at lifted
  have first : (initList ThinSeedRead input).stk=![input,[],[],[],[]] := by
    funext i
    fin_cases i <;> rfl
  have last : (haltList ThinSeedRead output).stk=![output,[],[],[],[]] := by
    funext i
    fin_cases i <;> rfl
  simp only [List.map_id,first,last,base,thinSeedMountedRead] at lifted
  exact lifted

/-- Read the prescribed number of fixed-width blocks directly from the supplied raw bit tape. -/
noncomputable def steinerUnaryThinSeedWordFrameMachine_run (m : ℕ) (bits : List Bool) :
    let width := thinModuloWidth m
    let answer := steinerFixedSeedWordsAnswer (m,width,bits)
    ThinSeedRun (steinerUnaryThinSeedWordFrameStart m bits) (steinerUnaryThinSeedWordFrameHalted m width answer)
      (6*m^2+29*m+25) := by
  intro width answer
  let sizeHeader := List.replicate width thinSeedHeaderMark++thinSeedHeaderEnd::bits.map thinSeedData
  have readWidth := thinSeedHeaderRun .width m width (bits.map thinSeedData)
  have readCount := thinSeedHeaderRun .count m width sizeHeader
  have reader := thinSeedReadRun m width bits
  have stop : ThinSeedRun (thinSeedCfg (some .finish) m width [] answer)
    (steinerUnaryThinSeedWordFrameHalted m width answer) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinSeedThen (thinSeedThen (thinSeedThen (thinSeedThen
    (thinSeedMeasureRun m bits) readWidth) readCount) reader) stop
  change ThinSeedRun _ _ ((7*m+6)+(3*width+4)+(3*m+4)+((3*width+5)*m+4*width+10)+1) at run
  have widthBound : width≤2*m := Nat.mul_le_mul_left 2 (uniformProposalWidth_le m)
  have wordsBound : (3*width)*m≤6*m^2 := by
    calc
      _ ≤ (3*(2*m))*m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 3 widthBound)
      _ = _ := by ring
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  rw [Nat.add_mul]
  omega

/-- A complete fixed-width bit array returns exactly those words and the unread suffix. -/
noncomputable def steinerUnaryThinSeedWordFrameMachine_rows (m : ℕ) (rows : List (Fin (thinModuloWidth m) → Bool))
    (tail : List Bool) (count : rows.length=m) :
    ThinSeedRun (steinerUnaryThinSeedWordFrameStart m (rows.flatMap List.ofFn++tail))
      (steinerUnaryThinSeedWordFrameHalted m (thinModuloWidth m)
        (encodeSteinerSeedWordRows (thinModuloWidth m) (rows.map (uniformBitsEquiv (thinModuloWidth m))) tail))
      (6*m^2+29*m+25) := by
  have run := steinerUnaryThinSeedWordFrameMachine_run m (rows.flatMap List.ofFn++tail)
  have read := consumeSteinerSeedWords_prefix (thinModuloWidth m) rows tail
  rw [count] at read
  simpa only [steinerFixedSeedWordsAnswer,read,Option.map_some,Option.getD_some] using run

end OnlineReachabilityPreservers
