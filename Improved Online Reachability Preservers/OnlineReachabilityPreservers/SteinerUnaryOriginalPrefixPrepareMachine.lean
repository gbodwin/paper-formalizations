import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixFields
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Reframe the actual early-return archives as the live input tapes of the late workers. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PrefixPrepOld := SteinerForestScheduledLegEndpointSymbol
private abbrev PrefixPrepNew := SteinerGraphSeedStartSymbol
private abbrev PrefixPrepSymbol := PrefixPrepOld ⊕ PrefixPrepNew
private abbrev PrefixPrepWord := List PrefixPrepSymbol
private abbrev PrefixPrepTapes := Fin 7 → PrefixPrepWord
private abbrev PrefixPrepRegister := Option PrefixPrepSymbol

private instance : DecidableEq PrefixPrepOld := steinerOriginalPrefixArchiveDecidableEq
private instance : DecidableEq PrefixPrepNew := inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PrefixPrepOld := (steinerUnaryForestOriginalRoutedEarlyReplayMachine 0).Γk₀Fin
private instance : Fintype PrefixPrepNew := (steinerUnaryGraphSeedStartMachine 0).Γk₀Fin

private inductive PrefixPrepField where
  | bits | graph | requests
  deriving DecidableEq

private inductive PrefixPrepLabel where
  | dropContext | scan (field : PrefixPrepField) | rawDivider | copyQueue | restoreQueue | reverseRows
  deriving DecidableEq

private instance : Fintype PrefixPrepLabel where
  elems := {.dropContext,.scan .bits,.scan .graph,.scan .requests,.rawDivider,.copyQueue,.restoreQueue,.reverseRows}
  complete label := by cases label with
    | scan field => cases field <;> decide
    | _ => decide

private abbrev PrefixPrepCode := StackMachineTag.Program (Fin 7) PrefixPrepSymbol PrefixPrepLabel PrefixPrepRegister
private def prefixPrepDivider : PrefixPrepSymbol := Sum.inl steinerOriginalPrefixArchiveDivider
private def prefixPrepRawDivider : PrefixPrepSymbol := Sum.inr (Sum.inr (Sum.inl false))

private def prefixPrepSource : PrefixPrepField → Fin 7
  | .bits | .graph => 0
  | .requests => 3
private def prefixPrepDestination : PrefixPrepField → Fin 7
  | .bits | .graph => 5
  | .requests => 4
private theorem prefixPrepApart (field : PrefixPrepField) : prefixPrepSource field≠prefixPrepDestination field := by
  cases field <;> decide

private def prefixPrepAccept (field : PrefixPrepField) : Option PrefixPrepSymbol → Bool
  | none => false
  | some symbol => match field with
    | .graph => true
    | .bits | .requests => decide (symbol≠prefixPrepDivider)

private def prefixPrepRecode (field : PrefixPrepField) : PrefixPrepSymbol → PrefixPrepSymbol
  | .inr value => Sum.inr value
  | .inl source => Sum.inr (match field with
    | .bits => steinerOriginalPrefixContextBit source
    | .graph => steinerOriginalPrefixContextGraphAtom source
    | .requests => steinerOriginalPrefixRequestAtom source)

private def prefixPrepAfter : PrefixPrepField → PrefixPrepLabel
  | .bits => .rawDivider
  | .graph => .copyQueue
  | .requests => .reverseRows

private def prefixPrepScan (field : PrefixPrepField) : PrefixPrepCode :=
  pop (prefixPrepSource field) (fun _ seen => seen) <|
    branch (prefixPrepAccept field)
      (push (prefixPrepDestination field) (fun seen => prefixPrepRecode field (seen.getD prefixPrepDivider)) <|
       load (fun _ => none) (goto fun _ => .scan field))
      (load (fun _ => none) (goto fun _ => prefixPrepAfter field))

private def prefixPrepQueueCopy : StackWordCopy (Fin 7) PrefixPrepSymbol PrefixPrepLabel PrefixPrepRegister where
  source := 1
  scratch := 2
  destination := 3
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyQueue
  restore := .restoreQueue
  after := some (.scan .requests)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def prefixPrepReverse : StackPrefixMove (Fin 7) PrefixPrepSymbol PrefixPrepLabel PrefixPrepRegister where
  source := 4
  destination := 6
  apart := by decide
  delimiter := none
  insert := []
  again := .reverseRows
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def prefixPrepProgram : PrefixPrepLabel → PrefixPrepCode
  | .dropContext => pop 0 (fun _ _ => none) (goto fun _ => .scan .bits)
  | .scan field => prefixPrepScan field
  | .rawDivider => push 5 (fun _ => prefixPrepRawDivider) (goto fun _ => .scan .graph)
  | .copyQueue => prefixPrepQueueCopy.scanCode
  | .restoreQueue => prefixPrepQueueCopy.restorePart.code
  | .reverseRows => prefixPrepReverse.code

/-- Produce the exact late raw input and chronological row queue from the early machine's two saved words. -/
abbrev steinerUnaryOriginalPrefixPrepareMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 5
  Γ _ := PrefixPrepSymbol
  Λ := PrefixPrepLabel
  σ := PrefixPrepRegister
  main := .dropContext
  initialState := none
  m := prefixPrepProgram

private abbrev PrefixPrepHost := steinerUnaryOriginalPrefixPrepareMachine
private abbrev PrefixPrepRun (first last : PrefixPrepHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PrefixPrepHost.step first (some last) ticks
private def prefixPrepTable (context saved frontier reversed raw queue : PrefixPrepWord) : PrefixPrepTapes :=
  ![context,saved,[],frontier,reversed,raw,queue]
private def prefixPrepCfg (label : Option PrefixPrepLabel) (tapes : PrefixPrepTapes) : PrefixPrepHost.Cfg :=
  ⟨label,none,tapes⟩

/-- The supplied tape words are the reversed context and late remainder returned by early replay. -/
def steinerUnaryOriginalPrefixPrepareStart (context saved : List PrefixPrepOld) : PrefixPrepHost.Cfg :=
  prefixPrepCfg (some .dropContext) (prefixPrepTable (context.map Sum.inl) (saved.map Sum.inl) [] [] [] [])

/-- Retain the saved late archive and frontier. Return the raw input and chronological rows on tapes 5 and 6. -/
def steinerUnaryOriginalPrefixPrepareHalted (saved frontier : List PrefixPrepOld) (raw queue : List PrefixPrepNew) :
    PrefixPrepHost.Cfg :=
  prefixPrepCfg none (prefixPrepTable [] (saved.map Sum.inl) (frontier.map Sum.inl) [] (raw.map Sum.inr) (queue.map Sum.inr))

private def prefixPrepThen {first middle last : PrefixPrepHost.Cfg} {x y : ℕ}
    (before : PrefixPrepRun first middle x) (after : PrefixPrepRun middle last y) : PrefixPrepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def prefixPrepLocation (field : PrefixPrepField) (word old : PrefixPrepWord) (tapes : PrefixPrepTapes) :
    PrefixPrepTapes :=
  Function.update (Function.update tapes (prefixPrepDestination field) old) (prefixPrepSource field) word

private theorem prefixPrepScanOne (field : PrefixPrepField) (value : PrefixPrepSymbol)
    (rest old : PrefixPrepWord) (tapes : PrefixPrepTapes) (allowed : prefixPrepAccept field (some value)=true) :
    PrefixPrepHost.step (prefixPrepCfg (some (.scan field)) (prefixPrepLocation field (value::rest) old tapes)) =
    some (prefixPrepCfg (some (.scan field)) (prefixPrepLocation field rest (prefixPrepRecode field value::old) tapes)) := by
  change some (TM2.stepAux (prefixPrepScan field) none (prefixPrepLocation field (value::rest) old tapes))=_
  simp only [prefixPrepScan,prefixPrepLocation,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_cons,List.tail_cons,
    allowed,Bool.cond_true,Option.getD_some,Function.update_of_ne (prefixPrepApart field).symm,
    Function.update_comm (prefixPrepApart field)]
  rfl

private theorem prefixPrepScanDone (field : PrefixPrepField) (boundary old : PrefixPrepWord) (tapes : PrefixPrepTapes)
    (stop : prefixPrepAccept field boundary.head?=false) :
    PrefixPrepHost.step (prefixPrepCfg (some (.scan field)) (prefixPrepLocation field boundary old tapes)) =
    some (prefixPrepCfg (some (prefixPrepAfter field)) (prefixPrepLocation field boundary.tail old tapes)) := by
  change some (TM2.stepAux (prefixPrepScan field) none (prefixPrepLocation field boundary old tapes))=_
  simp only [prefixPrepScan,prefixPrepLocation,TM2.stepAux,Function.update_self,Function.update_idem,stop,Bool.cond_false]
  rfl

private def prefixPrepScanEval (field : PrefixPrepField) (word boundary old : PrefixPrepWord) (tapes : PrefixPrepTapes)
    (allowed : ∀ value∈word, prefixPrepAccept field (some value)=true) (stop : prefixPrepAccept field boundary.head?=false) :
    PrefixPrepRun (prefixPrepCfg (some (.scan field)) (prefixPrepLocation field (word++boundary) old tapes))
      (prefixPrepCfg (some (prefixPrepAfter field))
        (prefixPrepLocation field boundary.tail (word.reverse.map (prefixPrepRecode field)++old) tapes)) (word.length+1) := by
  induction word generalizing old with
  | nil => exact ⟨⟨1,prefixPrepScanDone field boundary old tapes stop⟩,Nat.le_refl _⟩
  | cons head rest ih =>
    have first : PrefixPrepRun (prefixPrepCfg (some (.scan field)) (prefixPrepLocation field (head::(rest++boundary)) old tapes))
      (prefixPrepCfg (some (.scan field)) (prefixPrepLocation field (rest++boundary) (prefixPrepRecode field head::old) tapes)) 1 :=
      ⟨⟨1,prefixPrepScanOne field head (rest++boundary) old tapes (allowed head List.mem_cons_self)⟩,le_rfl⟩
    have following := ih (prefixPrepRecode field head::old) (fun value h => allowed value (List.mem_cons_of_mem _ h))
    simpa only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
      List.cons_append,List.nil_append,List.length_cons,Nat.add_comm 1,Nat.add_assoc] using prefixPrepThen first following

private def prefixPrepScanRun (field : PrefixPrepField) (word boundary : PrefixPrepWord) (tapes : PrefixPrepTapes)
    (shape : tapes (prefixPrepSource field)=word++boundary)
    (allowed : ∀ value∈word, prefixPrepAccept field (some value)=true) (stop : prefixPrepAccept field boundary.head?=false) :
    PrefixPrepRun (prefixPrepCfg (some (.scan field)) tapes)
      (prefixPrepCfg (some (prefixPrepAfter field)) (prefixPrepLocation field boundary.tail
        (word.reverse.map (prefixPrepRecode field)++tapes (prefixPrepDestination field)) tapes)) (word.length+1) := by
  have run := prefixPrepScanEval field word boundary (tapes (prefixPrepDestination field)) tapes allowed stop
  have start : prefixPrepLocation field (word++boundary) (tapes (prefixPrepDestination field)) tapes=tapes := by
    simp only [prefixPrepLocation,← shape,Function.update_eq_self]
  rwa [start] at run

private theorem prefixPrepRecoded (field : PrefixPrepField) (word : List PrefixPrepOld) :
    ((word.reverse.map Sum.inl).reverse.map (prefixPrepRecode field)) =
      (word.map (match field with
        | .bits => steinerOriginalPrefixContextBit
        | .graph => steinerOriginalPrefixContextGraphAtom
        | .requests => steinerOriginalPrefixRequestAtom)).map Sum.inr := by
  cases field <;> simp only [← List.map_reverse,List.reverse_reverse,List.map_map,Function.comp_def,prefixPrepRecode]

private theorem prefixPrepOldSafe (field : PrefixPrepField) (word : List PrefixPrepOld)
    (safe : steinerOriginalPrefixArchiveDivider∉word) :
    ∀ value∈word.map (Sum.inl : PrefixPrepOld → PrefixPrepSymbol), prefixPrepAccept field (some value)=true := by
  intro value member
  obtain ⟨original,seen,rfl⟩ := List.mem_map.mp member
  have apart : original≠steinerOriginalPrefixArchiveDivider := fun eq => safe (eq ▸ seen)
  have distinct : (Sum.inl original : PrefixPrepSymbol)≠prefixPrepDivider := fun eq => apart (Sum.inl.inj eq)
  cases field with
  | graph => rfl
  | bits => exact decide_eq_true distinct
  | requests => exact decide_eq_true distinct

private theorem prefixPrepSetContext (context saved frontier reversed raw queue word : PrefixPrepWord) :
    Function.update (prefixPrepTable context saved frontier reversed raw queue) 0 word =
      prefixPrepTable word saved frontier reversed raw queue := by
  funext i
  fin_cases i <;> rfl

private theorem prefixPrepSetFrontier (context saved frontier reversed raw queue word : PrefixPrepWord) :
    Function.update (prefixPrepTable context saved frontier reversed raw queue) 3 word =
      prefixPrepTable context saved word reversed raw queue := by
  funext i
  fin_cases i <;> rfl

private theorem prefixPrepSetReversed (context saved frontier reversed raw queue word : PrefixPrepWord) :
    Function.update (prefixPrepTable context saved frontier reversed raw queue) 4 word =
      prefixPrepTable context saved frontier word raw queue := by
  funext i
  fin_cases i <;> rfl

private theorem prefixPrepSetRaw (context saved frontier reversed raw queue word : PrefixPrepWord) :
    Function.update (prefixPrepTable context saved frontier reversed raw queue) 5 word =
      prefixPrepTable context saved frontier reversed word queue := by
  funext i
  fin_cases i <;> rfl

private theorem prefixPrepSetQueue (context saved frontier reversed raw queue word : PrefixPrepWord) :
    Function.update (prefixPrepTable context saved frontier reversed raw queue) 6 word =
      prefixPrepTable context saved frontier reversed raw word := by
  funext i
  fin_cases i <;> rfl

private def prefixPrepDrop (context saved : PrefixPrepWord) :
    PrefixPrepRun (prefixPrepCfg (some .dropContext) (prefixPrepTable context saved [] [] [] []))
      (prefixPrepCfg (some (.scan .bits)) (prefixPrepTable context.tail saved [] [] [] [])) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some (prefixPrepCfg (some (.scan .bits)) (Function.update (prefixPrepTable context saved [] [] [] []) 0 context.tail)))=_
  rw [prefixPrepSetContext]

private def prefixPrepMark (context saved raw : PrefixPrepWord) :
    PrefixPrepRun (prefixPrepCfg (some .rawDivider) (prefixPrepTable context saved [] [] raw []))
      (prefixPrepCfg (some (.scan .graph)) (prefixPrepTable context saved [] [] (prefixPrepRawDivider::raw) [])) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some (prefixPrepCfg (some (.scan .graph))
    (Function.update (prefixPrepTable context saved [] [] raw []) 5 (prefixPrepRawDivider::raw))))=_
  rw [prefixPrepSetRaw]

private noncomputable def prefixPrepOriginal (graph bits saved : List PrefixPrepOld)
    (safeBits : steinerOriginalPrefixArchiveDivider∉bits) :
    let context := (graph++steinerOriginalPrefixArchiveDivider::(bits++[steinerOriginalPrefixArchiveDivider])).reverse
    let raw := graph.map steinerOriginalPrefixContextGraphAtom++
      Sum.inr (Sum.inl false)::bits.map steinerOriginalPrefixContextBit
    PrefixPrepRun (steinerUnaryOriginalPrefixPrepareStart context saved)
      (prefixPrepCfg (some .copyQueue) (prefixPrepTable [] (saved.map Sum.inl) [] [] (raw.map Sum.inr) []))
      (bits.length+graph.length+4) := by
  intro context raw
  let archive := saved.map (Sum.inl : PrefixPrepOld → PrefixPrepSymbol)
  let backGraph := graph.reverse.map (Sum.inl : PrefixPrepOld → PrefixPrepSymbol)
  let backBits := bits.reverse.map (Sum.inl : PrefixPrepOld → PrefixPrepSymbol)
  let bitTape := (bits.map steinerOriginalPrefixContextBit).map (Sum.inr : PrefixPrepNew → PrefixPrepSymbol)
  let pending := backBits++prefixPrepDivider::backGraph
  have contextShape : context.map Sum.inl=prefixPrepDivider::pending := by
    simp only [context,pending,backBits,backGraph,List.reverse_append,List.reverse_cons,List.reverse_nil,List.map_append,
      List.map_cons,List.cons_append,List.append_assoc,List.nil_append,prefixPrepDivider]
  have enter := prefixPrepDrop (context.map Sum.inl) archive
  have next : (context.map Sum.inl).tail=pending := by rw [contextShape]; rfl
  rw [next] at enter
  let bitsStart := prefixPrepTable pending archive [] [] [] []
  have allowed := prefixPrepOldSafe .bits bits.reverse (by simpa only [List.mem_reverse] using safeBits)
  have convert := prefixPrepScanRun .bits backBits (prefixPrepDivider::backGraph) bitsStart rfl allowed rfl
  have vacant : bitsStart (prefixPrepDestination .bits)=[] := rfl
  rw [vacant,List.append_nil,prefixPrepRecoded] at convert
  simp only [backBits,List.length_map] at convert
  change PrefixPrepRun (prefixPrepCfg (some (.scan .bits)) bitsStart)
    (prefixPrepCfg (some .rawDivider) (Function.update (Function.update bitsStart 5 bitTape) 0 backGraph))
    (bits.reverse.length+1) at convert
  rw [show bitsStart=prefixPrepTable pending archive [] [] [] [] from rfl,
    prefixPrepSetRaw,prefixPrepSetContext,List.length_reverse] at convert
  have mark := prefixPrepMark backGraph archive bitTape
  let graphStart := prefixPrepTable backGraph archive [] [] (prefixPrepRawDivider::bitTape) []
  have transfer := prefixPrepScanRun .graph backGraph [] graphStart (by simp only [List.append_nil]; rfl)
    (fun value _ => rfl) rfl
  have rewriteRaw : (backGraph.reverse.map (prefixPrepRecode .graph))++graphStart (prefixPrepDestination .graph) =raw.map Sum.inr := by
    change ((graph.reverse.map Sum.inl).reverse.map (prefixPrepRecode .graph))++prefixPrepRawDivider::bitTape=_
    rw [prefixPrepRecoded]
    simp only [raw,List.map_append,List.map_cons]
    rfl
  rw [rewriteRaw] at transfer
  simp only [backGraph,List.length_map] at transfer
  change PrefixPrepRun (prefixPrepCfg (some (.scan .graph)) graphStart)
    (prefixPrepCfg (some .copyQueue) (Function.update (Function.update graphStart 5 (raw.map Sum.inr)) 0 []))
    (graph.reverse.length+1) at transfer
  rw [show graphStart=prefixPrepTable backGraph archive [] [] (prefixPrepRawDivider::bitTape) [] from rfl,
    prefixPrepSetRaw,prefixPrepSetContext,List.length_reverse] at transfer
  have all := prefixPrepThen (prefixPrepThen (prefixPrepThen enter convert) mark) transfer
  simpa only [steinerUnaryOriginalPrefixPrepareStart,archive,
    show 1+(bits.length+1)+1+(graph.length+1)=bits.length+graph.length+4 by omega] using all

private noncomputable def prefixPrepQueue (requests frontier : List PrefixPrepOld) (raw : List PrefixPrepNew)
    (safe : steinerOriginalPrefixArchiveDivider∉requests) :
    let saved := (requests++steinerOriginalPrefixArchiveDivider::frontier).reverse
    let rows := requests.map steinerOriginalPrefixRequestAtom
    PrefixPrepRun (prefixPrepCfg (some .copyQueue) (prefixPrepTable [] (saved.map Sum.inl) [] [] (raw.map Sum.inr) []))
      (steinerUnaryOriginalPrefixPrepareHalted saved frontier raw rows) (2*saved.length+2*requests.length+4) := by
  intro saved rows
  let stored := saved.map (Sum.inl : PrefixPrepOld → PrefixPrepSymbol)
  let keep := raw.map (Sum.inr : PrefixPrepNew → PrefixPrepSymbol)
  let forward := requests.map (Sum.inl : PrefixPrepOld → PrefixPrepSymbol)
  let tail := frontier.map (Sum.inl : PrefixPrepOld → PrefixPrepSymbol)
  let directed := rows.map (Sum.inr : PrefixPrepNew → PrefixPrepSymbol)
  let ready := prefixPrepTable [] stored [] [] keep []
  have exposes : stored.reverse=forward++prefixPrepDivider::tail := by
    simp only [stored,saved,forward,tail,prefixPrepDivider,← List.map_reverse,List.reverse_reverse,List.map_append,List.map_cons]
  have copy := prefixPrepQueueCopy.run (host := prefixPrepProgram) rfl rfl stored ready rfl rfl
  change PrefixPrepRun (prefixPrepCfg (some .copyQueue) ready)
    (prefixPrepCfg (some (.scan .requests)) (Function.update ready 3 (stored.reverse++[]))) _ at copy
  rw [List.append_nil,exposes,show ready=prefixPrepTable [] stored [] [] keep [] from rfl,prefixPrepSetFrontier,
    show stored.length=saved.length from List.length_map _] at copy
  let openQueue := prefixPrepTable [] stored (forward++prefixPrepDivider::tail) [] keep []
  have scan := prefixPrepScanRun .requests forward (prefixPrepDivider::tail) openQueue rfl (prefixPrepOldSafe .requests requests safe) rfl
  have write : forward.reverse.map (prefixPrepRecode .requests)++openQueue (prefixPrepDestination .requests)=directed.reverse := by
    simp only [forward,directed,rows,← List.map_reverse,List.map_map,Function.comp_def,prefixPrepRecode,
      show openQueue (prefixPrepDestination .requests)=[] from rfl,List.append_nil]
  rw [write] at scan
  simp only [forward,List.length_map] at scan
  change PrefixPrepRun (prefixPrepCfg (some (.scan .requests)) openQueue)
    (prefixPrepCfg (some .reverseRows) (Function.update (Function.update openQueue 4 directed.reverse) 3 tail))
    (requests.length+1) at scan
  rw [show openQueue=prefixPrepTable [] stored (forward++prefixPrepDivider::tail) [] keep [] from rfl,
    prefixPrepSetReversed,prefixPrepSetFrontier] at scan
  let rev := prefixPrepTable [] stored tail directed.reverse keep []
  have reverse := prefixPrepReverse.runAll (host := prefixPrepProgram) rfl directed.reverse rev rfl rfl
  change PrefixPrepRun (prefixPrepCfg (some .reverseRows) rev)
    (prefixPrepCfg none (Function.update (Function.update rev 6 (directed.reverse.reverse++[])) 4 []))
    (directed.reverse.length+1) at reverse
  rw [List.reverse_reverse,List.append_nil,show rev=prefixPrepTable [] stored tail directed.reverse keep [] from rfl,
    prefixPrepSetQueue,prefixPrepSetReversed,List.length_reverse,
    show directed.length=requests.length by simp only [directed,rows,List.length_map]] at reverse
  have all := prefixPrepThen (prefixPrepThen copy scan) reverse
  simpa only [steinerUnaryOriginalPrefixPrepareHalted,stored,tail,keep,directed,
    show 2*saved.length+2+(requests.length+1)+(requests.length+1)=2*saved.length+2*requests.length+4 by omega] using all

/-- The two archives are scanned at most four times, plus a constant number of boundary transitions. -/
noncomputable def steinerUnaryOriginalPrefixPrepareClock : Polynomial ℕ := Polynomial.C 4*Polynomial.X+Polynomial.C 8

/-- Translate the returned archives into the exact original graph/tape and queue, with affine transition cost. -/
noncomputable def steinerUnaryOriginalPrefixPrepareMachine_run {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let old := steinerForestOriginalRoutedEarlyReplayTapes height graph arrivals tape
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let late := (distinctNonselfTrace arrivals).drop (steinerEarlyCutoff n)
    let queue := encodeSteinerUnaryCutRowStream late
    PrefixPrepRun (steinerUnaryOriginalPrefixPrepareStart (old 114) (old 117))
      (steinerUnaryOriginalPrefixPrepareHalted (old 117) (steinerOriginalPrefixFrontier arrivals) raw queue)
      (steinerUnaryOriginalPrefixPrepareClock.eval ((old 114).length+(old 117).length)) := by
  intro old raw late queue
  let fields := steinerOriginalPrefixContextFields graph tape
  let requests := late.flatMap steinerForestOriginalRoundArrivalWord
  let tail := steinerOriginalPrefixFrontier arrivals
  let saved := (requests++steinerOriginalPrefixArchiveDivider::tail).reverse
  have shape := steinerOriginalPrefixEarlyArchives height graph arrivals tape
  have rawWord : fields.1.map steinerOriginalPrefixContextGraphAtom++
      Sum.inr (Sum.inl false)::fields.2.map steinerOriginalPrefixContextBit=raw :=
    steinerOriginalPrefixContextFields_raw graph tape
  have lateWord : requests.map steinerOriginalPrefixRequestAtom=queue := steinerOriginalPrefixRequests_word late
  have oldContext : old 114=(fields.1++steinerOriginalPrefixArchiveDivider::(fields.2++[steinerOriginalPrefixArchiveDivider])).reverse :=
    shape.2.1
  have first : PrefixPrepRun (steinerUnaryOriginalPrefixPrepareStart (old 114) saved)
    (prefixPrepCfg (some .copyQueue) (prefixPrepTable [] (saved.map Sum.inl) [] [] (raw.map Sum.inr) []))
    (fields.2.length+fields.1.length+4) := by
    rw [oldContext,← rawWord]
    exact prefixPrepOriginal fields.1 fields.2 saved (steinerOriginalPrefixContextFields_safe graph tape).2
  have second : PrefixPrepRun (prefixPrepCfg (some .copyQueue) (prefixPrepTable [] (saved.map Sum.inl) [] [] (raw.map Sum.inr) []))
      (steinerUnaryOriginalPrefixPrepareHalted saved tail raw queue) (2*saved.length+2*requests.length+4) := by
    rw [← lateWord]
    exact prefixPrepQueue requests tail raw (steinerOriginalPrefixRequests_safe late)
  have combined := prefixPrepThen first second
  have exactSaved : old 117=saved := shape.2.2
  rw [← exactSaved] at combined
  refine ⟨combined.toEvalsTo,combined.steps_le_m.trans ?_⟩
  have contextLen : (old 114).length=fields.1.length+fields.2.length+2 := by
    rw [oldContext]
    simp only [List.length_reverse,List.length_append,List.length_cons,List.length_nil]
    omega
  have lateFits : requests.length≤(old 117).length := by
    rw [exactSaved]
    simp only [saved,List.length_reverse,List.length_append,List.length_cons]
    omega
  simp only [steinerUnaryOriginalPrefixPrepareClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,contextLen]
  omega

end OnlineReachabilityPreservers
