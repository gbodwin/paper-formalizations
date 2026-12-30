import OnlineReachabilityPreservers.SteinerUnaryForestRequestPacketMachine
import OnlineReachabilityPreservers.SteinerUnaryForestPriceFieldsMachine

/-! Convert the exact calculated cardinality and price fields to the weighted trace startup format. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The exact chronological alphabet and the input pricing alphabet have distinct tags. -/
abbrev SteinerForestWeightedStartupSymbol := SteinerForestRequestPacketSymbol ⊕ SteinerForestPriceTableSymbol

instance instDecidableEqSteinerForestWeightedStartupSymbol : DecidableEq SteinerForestWeightedStartupSymbol := by
  haveI : DecidableEq SteinerForestPriceFramesSymbol := inferInstanceAs (DecidableEq (Unit ⊕ SteinerForestArcPriceSymbol))
  haveI : DecidableEq SteinerWeightedBootSymbol := inferInstanceAs (DecidableEq (Unit ⊕ (SteinerAlignmentSymbol ⊕ Option Bool)))
  have table : DecidableEq SteinerForestPriceTableSymbol :=
    inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestPriceFramesSymbol ⊕ (SteinerWeightedBootSymbol ⊕ Bool))))
  exact @instDecidableEqSum _ _ instDecidableEqSteinerForestRequestPacketSymbol table

/-- This outer separator belongs only to the startup input and its trailing intrinsic mask. -/
def steinerForestWeightedStartupBoundary : SteinerForestWeightedStartupSymbol := .inr (.inl ())

/-- The weighted input symbols occupy the same branch as the chronological request output. -/
def steinerForestWeightedStartupSymbol (value : SteinerWeightedSharedTraceSymbol) : SteinerForestWeightedStartupSymbol :=
  Sum.inl (Sum.inl value)

private abbrev ForestWeightedStartupSymbol := SteinerForestWeightedStartupSymbol
private abbrev startupBoundary := steinerForestWeightedStartupBoundary
private def startupWeightedMark : ForestWeightedStartupSymbol := steinerForestWeightedStartupSymbol (.inl ())
private def startupField (value : Option Bool) : ForestWeightedStartupSymbol :=
  steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol value)
private def startupBoot (value : SteinerWeightedBootSymbol) : ForestWeightedStartupSymbol :=
  steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceBootSymbol value)
private def startupReadBoot : Option ForestWeightedStartupSymbol → Option SteinerWeightedBootSymbol
  | some (.inr (.inr (.inr (.inl value)))) => some value
  | _ => none
private def startupReadFlag : Option ForestWeightedStartupSymbol → Option Bool
  | some (.inr (.inr (.inr (.inr value)))) => some value
  | _ => none
private def startupInputBoot (value : SteinerWeightedBootSymbol) : ForestWeightedStartupSymbol := .inr (.inr (.inr (.inl value)))
private def startupInputFlag (value : Bool) : ForestWeightedStartupSymbol := .inr (.inr (.inr (.inr value)))
private def startupTallies (n : ℕ) : List ForestWeightedStartupSymbol := List.replicate n (startupField (some true))
private def startupFlags (flags : List Bool) : List ForestWeightedStartupSymbol := flags.map (startupField ∘ some)
private def startupPaidBoot (value : Option Bool) : SteinerWeightedBootSymbol := Sum.inr (Sum.inr value)

/-- The counted forest size precedes the exact priced fields, paid keys, and zero-price flags. -/
def encodeSteinerUnaryForestWeightedStartup {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (flags : List Bool) : List ForestWeightedStartupSymbol :=
  startupTallies n++startupBoundary::(encodeSteinerUnaryForestWeightedFields prices paid flags).map Sum.inr

/-- The original weighted trace prefix and the separate reusable zero-price flag column. -/
def steinerUnaryForestWeightedStartupAnswer {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (flags : List Bool) : List ForestWeightedStartupSymbol :=
  ((encodeSteinerUnaryWeightedBoot prices).map steinerWeightedSharedTraceBootSymbol++
    encodeSteinerUnaryWeightedSharedTraceSuffix paid []).map steinerForestWeightedStartupSymbol++startupBoundary::startupFlags flags

private def startupWord (n : ℕ) (boot : List SteinerWeightedBootSymbol) (paid : List (Option Bool)) (flags : List Bool) : List ForestWeightedStartupSymbol :=
  startupTallies n++startupBoundary::(boot.map startupInputBoot++startupBoundary::
    (paid.map (startupInputBoot ∘ startupPaidBoot)++startupBoundary::flags.map startupInputFlag))

private def startupPrefix (n : ℕ) (boot : List SteinerWeightedBootSymbol) (paid : List (Option Bool)) : List ForestWeightedStartupSymbol :=
  boot.map startupBoot++startupWeightedMark::(paid.map startupField++startupWeightedMark::(startupTallies n++[startupWeightedMark]))

private theorem startupInput_exact {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (flags : List Bool) :
    encodeSteinerUnaryForestWeightedStartup prices paid flags =
      startupWord n (encodeSteinerUnaryWeightedBoot prices) (encodeSteinerUnaryArcRows (paid.map steinerUnaryArcValues)) flags := by
  simp only [encodeSteinerUnaryForestWeightedStartup,encodeSteinerUnaryForestWeightedFields,startupWord,List.map_append,List.map_cons,List.map_map]
  rfl

private theorem startupAnswer_exact {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (flags : List Bool) :
    steinerUnaryForestWeightedStartupAnswer prices paid flags =
      startupPrefix n (encodeSteinerUnaryWeightedBoot prices) (encodeSteinerUnaryArcRows (paid.map steinerUnaryArcValues))++
        startupBoundary::startupFlags flags := by
  let keys := encodeSteinerUnaryArcRows (paid.map steinerUnaryArcValues)
  let boot := (encodeSteinerUnaryWeightedBoot prices).map steinerWeightedSharedTraceBootSymbol
  let W := (Sum.inl () : SteinerWeightedSharedTraceSymbol)
  let count : List (Option Bool) := List.replicate n (some true)
  unfold steinerUnaryForestWeightedStartupAnswer
  simp only [encodeSteinerUnaryWeightedSharedTraceSuffix,List.flatMap_nil,List.append_nil]
  change (boot++W::((keys.map steinerWeightedSharedTraceFieldSymbol++[W])++
    (count.map steinerWeightedSharedTraceFieldSymbol++[W]))).map steinerForestWeightedStartupSymbol++
    startupBoundary::startupFlags flags = _
  simp only [startupPrefix,boot,keys,W,count,startupTallies,List.map_append,List.map_cons,List.map_nil,List.map_map,
    List.map_replicate,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private inductive ForestWeightedStartupLabel where
  | count | copyBoot (paid : Bool) | placeCount | flags | reverseFlags | reversePrefix
  deriving Fintype
private abbrev ForestWeightedStartupCode := StackMachineTag.Program (Fin 5) ForestWeightedStartupSymbol ForestWeightedStartupLabel (Option ForestWeightedStartupSymbol)
private abbrev ForestWeightedStartupTapes := Fin 5 → List ForestWeightedStartupSymbol

private def startupNext (label : ForestWeightedStartupLabel) : ForestWeightedStartupCode := load (fun _ => none) (goto fun _ => label)
private def startupMove (source destination : Fin 5) (apart : source ≠ destination)
    (delimiter : Option ForestWeightedStartupSymbol) (insert : List ForestWeightedStartupSymbol) (again : ForestWeightedStartupLabel) (after : Option ForestWeightedStartupLabel) :
    StackPrefixMove (Fin 5) ForestWeightedStartupSymbol ForestWeightedStartupLabel (Option ForestWeightedStartupSymbol) where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def startupCountMove := startupMove 0 1 (by decide) (some startupBoundary) [] .count (some (.copyBoot false))
private def startupPlaceCount := startupMove 1 2 (by decide) none [startupWeightedMark] .placeCount (some .flags)
private def startupReverseFlags := startupMove 3 4 (by decide) none [startupBoundary] .reverseFlags (some .reversePrefix)
private def startupReversePrefix := startupMove 2 4 (by decide) none [] .reversePrefix none
private def startupAfterBoot (paid : Bool) : ForestWeightedStartupLabel := if paid then .placeCount else .copyBoot true

private def startupProgram : ForestWeightedStartupLabel → ForestWeightedStartupCode
  | .count => startupCountMove.code
  | .copyBoot paid => pop 0 (fun _ seen => seen) <|
    branch (fun seen => (startupReadBoot seen).isSome)
      (push 2 (fun seen => startupBoot ((startupReadBoot seen).getD (Sum.inl ()))) (startupNext (.copyBoot paid)))
      (push 2 (fun _ => startupWeightedMark) (startupNext (startupAfterBoot paid)))
  | .placeCount => startupPlaceCount.code
  | .flags => pop 0 (fun _ seen => seen) <|
    branch (fun seen => (startupReadFlag seen).isSome)
      (push 3 (fun seen => startupField (startupReadFlag seen)) (startupNext .flags)) (startupNext .reverseFlags)
  | .reverseFlags => startupReverseFlags.code
  | .reversePrefix => startupReversePrefix.code

/-- Pass the exact startup and paid words, append the cardinality, and separate the flags. -/
abbrev steinerUnaryForestWeightedStartupMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := ForestWeightedStartupSymbol
  Λ := ForestWeightedStartupLabel
  σ := Option ForestWeightedStartupSymbol
  m := startupProgram
  main := .count
  initialState := none

private structure ForestWeightedStartupWords where
  raw : List ForestWeightedStartupSymbol := []
  count : List ForestWeightedStartupSymbol := []
  fixed : List ForestWeightedStartupSymbol := []
  flags : List ForestWeightedStartupSymbol := []
  output : List ForestWeightedStartupSymbol := []

private def startupTapes (words : ForestWeightedStartupWords) : ForestWeightedStartupTapes := ![words.raw,words.count,words.fixed,words.flags,words.output]
private def startupCfg (label : Option ForestWeightedStartupLabel) (words : ForestWeightedStartupWords) : steinerUnaryForestWeightedStartupMachine.Cfg :=
  ⟨label,none,startupTapes words⟩

private abbrev ForestWeightedStartupRun (a b : steinerUnaryForestWeightedStartupMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestWeightedStartupMachine.step a (some b) clock
private def startupOne {a b : steinerUnaryForestWeightedStartupMachine.Cfg}
    (step : steinerUnaryForestWeightedStartupMachine.step a = some b) : ForestWeightedStartupRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩
private def startupThen {a b c : steinerUnaryForestWeightedStartupMachine.Cfg} {x y : ℕ}
    (first : ForestWeightedStartupRun a b x) (next : ForestWeightedStartupRun b c y) : ForestWeightedStartupRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def startupWithin {a b : steinerUnaryForestWeightedStartupMachine.Cfg} {x y : ℕ}
    (run : ForestWeightedStartupRun a b x) (fits : x ≤ y) : ForestWeightedStartupRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩
private theorem startupCfg_ext {a b : steinerUnaryForestWeightedStartupMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ port, a.stk port = b.stk port) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem startupBootStep (paid : Bool) (boot : SteinerWeightedBootSymbol) (rest count fixed : List ForestWeightedStartupSymbol) :
    steinerUnaryForestWeightedStartupMachine.step
      (startupCfg (some (.copyBoot paid)) {raw := startupInputBoot boot::rest,count := count,fixed := fixed}) =
      some (startupCfg (some (.copyBoot paid)) {raw := rest,count := count,fixed := startupBoot boot::fixed}) := by
  apply congrArg some
  apply startupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)

private theorem startupBootDone (paid : Bool) (remaining count fixed : List ForestWeightedStartupSymbol) :
    steinerUnaryForestWeightedStartupMachine.step
      (startupCfg (some (.copyBoot paid)) {raw := startupBoundary::remaining,count := count,fixed := fixed}) =
      some (startupCfg (some (startupAfterBoot paid)) {raw := remaining,count := count,fixed := startupWeightedMark::fixed}) := by
  apply congrArg some
  apply startupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)

private def startupCopyBootRun (paid : Bool) (boot : List SteinerWeightedBootSymbol) (remaining count fixed : List ForestWeightedStartupSymbol) :
    ForestWeightedStartupRun (startupCfg (some (.copyBoot paid)) {raw := boot.map startupInputBoot++startupBoundary::remaining,count := count,fixed := fixed})
      (startupCfg (some (startupAfterBoot paid)) {
        raw := remaining,count := count,
        fixed := startupWeightedMark::((boot.map startupBoot).reverse++fixed)}) (boot.length+1) := by
  induction boot generalizing fixed with
  | nil => exact startupOne (startupBootDone paid remaining count fixed)
  | cons head tail ih =>
    have first := startupOne (startupBootStep paid head (tail.map startupInputBoot++startupBoundary::remaining) count fixed)
    have rest := ih (startupBoot head::fixed)
    have run := startupThen first rest
    apply startupWithin (by
      simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using run)
    simp only [List.length_cons]
    omega

private theorem startupFlagStep (flag : Bool) (remaining fixed archive : List ForestWeightedStartupSymbol) :
    steinerUnaryForestWeightedStartupMachine.step (startupCfg (some .flags) {raw := startupInputFlag flag::remaining,fixed := fixed,flags := archive}) =
      some (startupCfg (some .flags) {raw := remaining,fixed := fixed,flags := startupField (some flag)::archive}) := by
  apply congrArg some
  apply startupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)

private theorem startupFlagDone (fixed archive : List ForestWeightedStartupSymbol) :
    steinerUnaryForestWeightedStartupMachine.step (startupCfg (some .flags) {fixed := fixed,flags := archive}) =
      some (startupCfg (some .reverseFlags) {fixed := fixed,flags := archive}) := by
  apply congrArg some
  apply startupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)

private def startupCopyFlagsRun (flags : List Bool) (fixed archive : List ForestWeightedStartupSymbol) :
    ForestWeightedStartupRun (startupCfg (some .flags) {raw := flags.map startupInputFlag,fixed := fixed,flags := archive})
      (startupCfg (some .reverseFlags) {fixed := fixed,flags := (startupFlags flags).reverse++archive}) (flags.length+1) := by
  induction flags generalizing archive with
  | nil => exact startupOne (startupFlagDone fixed archive)
  | cons flag tail ih =>
    have first := startupOne (startupFlagStep flag (tail.map startupInputFlag) fixed archive)
    have rest := ih (startupField (some flag)::archive)
    have run := startupThen first rest
    apply startupWithin (by
      simpa only [startupFlags,List.map_cons,Function.comp_apply,List.reverse_cons,List.append_assoc,List.singleton_append] using run)
    simp only [List.length_cons]
    omega

private theorem startupPrefix_reverse (n : ℕ) (boot : List SteinerWeightedBootSymbol) (paid : List (Option Bool)) :
    (startupPrefix n boot paid).reverse = startupWeightedMark::(startupTallies n++startupWeightedMark::
      ((paid.map startupField).reverse++startupWeightedMark::(boot.map startupBoot).reverse)) := by
  simp only [startupPrefix,startupTallies,List.reverse_append,List.reverse_cons,List.reverse_nil,List.reverse_replicate,
    List.append_assoc,List.nil_append,List.cons_append]

private def startupWholeMove (part : StackPrefixMove (Fin 5) ForestWeightedStartupSymbol ForestWeightedStartupLabel (Option ForestWeightedStartupSymbol))
    (code : startupProgram part.again = part.code) (delimiter : part.delimiter = none) (reset : part.initial = none)
    (word : List ForestWeightedStartupSymbol) (before after : ForestWeightedStartupWords) (source : startupTapes before part.source = word)
    (arranged : part.afterTapes word [] (startupTapes before) = startupTapes after) :
    ForestWeightedStartupRun (startupCfg (some part.again) before) (startupCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := startupProgram) code word (startupTapes before) source delimiter
  rw [arranged,reset] at run
  exact run

private def startupReadCount (n : ℕ) (remaining : List ForestWeightedStartupSymbol) :
    ForestWeightedStartupRun (startupCfg (some .count) {raw := startupTallies n++startupBoundary::remaining})
      (startupCfg (some (.copyBoot false)) {raw := remaining,count := (startupTallies n).reverse}) (n+1) := by
  let word := startupTallies n
  let before := startupTapes {raw := word++startupBoundary::remaining}
  let after := startupTapes {raw := remaining,count := word.reverse}
  have allowed (symbol : ForestWeightedStartupSymbol) (present : symbol ∈ word) : startupCountMove.accept (some symbol) = true := by
    obtain rfl := List.eq_of_mem_replicate present
    rfl
  have run := startupCountMove.run (host := startupProgram) rfl word (startupBoundary::remaining) before rfl allowed rfl
  have arranged : startupCountMove.afterTapes word (startupBoundary::remaining) before = after := by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _
  have size : word.length = n := List.length_replicate
  rw [arranged,size] at run
  exact run

private def startupAssemble (n : ℕ) (boot : List SteinerWeightedBootSymbol) (paid : List (Option Bool)) (flags : List Bool) :
    let fixed := startupPrefix n boot paid
    ForestWeightedStartupRun (startupCfg (some .count) {raw := startupWord n boot paid flags})
      (startupCfg none {output := fixed++startupBoundary::startupFlags flags})
      (2*n+boot.length+paid.length+2*flags.length+fixed.length+7) := by
  let count := startupTallies n
  let fixed := startupPrefix n boot paid
  let paidRaw := paid.map (startupInputBoot ∘ startupPaidBoot)
  let flagRaw := flags.map startupInputFlag
  let packed := boot.map startupInputBoot++startupBoundary::(paidRaw++startupBoundary::flagRaw)
  let archiveBoot := startupWeightedMark::(boot.map startupBoot).reverse
  let archivePaid := startupWeightedMark::((paid.map startupField).reverse++archiveBoot)
  let afterPaid : ForestWeightedStartupWords := {raw := flagRaw,count := count.reverse,fixed := archivePaid}
  let afterCount : ForestWeightedStartupWords := {raw := flagRaw,fixed := fixed.reverse}
  let beforeOutput : ForestWeightedStartupWords := {fixed := fixed.reverse,flags := (startupFlags flags).reverse}
  let outputSplit : ForestWeightedStartupWords := {fixed := fixed.reverse,output := startupBoundary::startupFlags flags}
  let outputFinal : ForestWeightedStartupWords := {output := fixed++startupBoundary::startupFlags flags}
  have openCount := startupReadCount n packed
  have copyBoot := startupCopyBootRun false boot (paidRaw++startupBoundary::flagRaw) count.reverse []
  rw [List.append_nil] at copyBoot
  have copyPaid := startupCopyBootRun true (paid.map startupPaidBoot) flagRaw count.reverse archiveBoot
  simp only [List.map_map,List.length_map] at copyPaid
  have paidOutput : List.map (startupBoot ∘ startupPaidBoot) paid = List.map startupField paid := rfl
  rw [paidOutput] at copyPaid
  have inserted := startupWholeMove startupPlaceCount rfl rfl rfl count.reverse afterPaid afterCount rfl (by
    funext port
    fin_cases port <;> first
    | rfl
    | change startupWeightedMark::(count.reverse.reverse++archivePaid) = fixed.reverse
      rw [List.reverse_reverse,startupPrefix_reverse])
  have copyFlags := startupCopyFlagsRun flags fixed.reverse []
  rw [List.append_nil] at copyFlags
  have reverseFlags := startupWholeMove startupReverseFlags rfl rfl rfl (startupFlags flags).reverse beforeOutput outputSplit rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (List.cons startupBoundary) ((List.append_nil _).trans (List.reverse_reverse _)))
  have finish := startupWholeMove startupReversePrefix rfl rfl rfl fixed.reverse outputSplit outputFinal rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (· ++ startupBoundary::startupFlags flags) (List.reverse_reverse fixed))
  have read := startupThen (startupThen openCount copyBoot) copyPaid
  have run := startupThen (startupThen (startupThen (startupThen read inserted) copyFlags) reverseFlags) finish
  apply startupWithin run
  simp only [List.length_reverse,startupFlags,List.length_map,count,startupTallies,List.length_replicate]
  change n+1+(boot.length+1)+(paid.length+1)+(n+1)+(flags.length+1)+(flags.length+1)+(fixed.length+1) ≤
    2*n+boot.length+paid.length+2*flags.length+fixed.length+7
  omega

private theorem startupWord_length (n : ℕ) (boot : List SteinerWeightedBootSymbol) (paid : List (Option Bool)) (flags : List Bool) :
    (startupWord n boot paid flags).length = n+boot.length+paid.length+flags.length+3 := by
  simp only [startupWord,startupTallies,List.length_append,List.length_cons,List.length_map,List.length_replicate]
  omega

private theorem startupPrefix_length (n : ℕ) (boot : List SteinerWeightedBootSymbol) (paid : List (Option Bool)) :
    (startupPrefix n boot paid).length = n+boot.length+paid.length+3 := by
  simp only [startupPrefix,startupTallies,List.length_append,List.length_cons,List.length_map,List.length_replicate,List.length_nil]
  omega

/-- The serialized startup and its separated mask grow by exactly one symbol. -/
theorem steinerUnaryForestWeightedStartupAnswer_length {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (flags : List Bool) :
    (steinerUnaryForestWeightedStartupAnswer prices paid flags).length = (encodeSteinerUnaryForestWeightedStartup prices paid flags).length+1 := by
  rw [startupAnswer_exact,startupInput_exact,startupWord_length]
  simp only [startupFlags,startupPrefix_length,List.length_append,List.length_cons,List.length_map]
  omega

/-- The adapter makes only linear scans of the supplied fixed fields. -/
def steinerUnaryForestWeightedStartupTime (X : ℕ) : ℕ := 3*X+1

/-- Write the complete weighted startup prefix and its separately framed intrinsic mask. -/
def steinerUnaryForestWeightedStartupMachine_run {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (paid : List (Fin n × Fin n)) (flags : List Bool) :
    let raw := encodeSteinerUnaryForestWeightedStartup prices paid flags
    TM2OutputsInTime steinerUnaryForestWeightedStartupMachine raw (some (steinerUnaryForestWeightedStartupAnswer prices paid flags))
      (steinerUnaryForestWeightedStartupTime raw.length) := by
  let raw := encodeSteinerUnaryForestWeightedStartup prices paid flags
  let answer := steinerUnaryForestWeightedStartupAnswer prices paid flags
  let boot := encodeSteinerUnaryWeightedBoot prices
  let keys := encodeSteinerUnaryArcRows (paid.map steinerUnaryArcValues)
  have first : raw = startupWord n boot keys flags := startupInput_exact prices paid flags
  have last : answer = startupPrefix n boot keys++startupBoundary::startupFlags flags := startupAnswer_exact prices paid flags
  have run := startupAssemble n boot keys flags
  change ForestWeightedStartupRun (startupCfg (some .count) {raw := startupWord n boot keys flags})
    (startupCfg none {output := startupPrefix n boot keys++startupBoundary::startupFlags flags}) _ at run
  rw [← first,← last] at run
  have init : initList steinerUnaryForestWeightedStartupMachine raw = startupCfg (some .count) {raw := raw} := by
    apply startupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  have haltEq : haltList steinerUnaryForestWeightedStartupMachine answer = startupCfg none {output := answer} := by
    apply startupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  rw [← init,← haltEq] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*n+boot.length+keys.length+2*flags.length+(startupPrefix n boot keys).length+7 ≤ steinerUnaryForestWeightedStartupTime raw.length
  rw [first,startupWord_length,startupPrefix_length]
  unfold steinerUnaryForestWeightedStartupTime
  omega

/-- The exact adapter has a single linear transition polynomial for all typed inputs. -/
noncomputable def steinerUnaryForestWeightedStartupMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List ((Fin n × Fin n) × Option ℕ) × List (Fin n × Fin n) × List Bool =>
        encodeSteinerUnaryForestWeightedStartup input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestWeightedStartupAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestWeightedStartupMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+Polynomial.C 1
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryForestWeightedStartupTime] using steinerUnaryForestWeightedStartupMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- The supplied words are precisely the native cardinality and price field outputs for the original graph. -/
theorem encodeSteinerUnaryForestWeightedStartup_graph {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (requests : List (Fin n × Fin n)) :
    let G := graph.toFinset
    let prepared := steinerUnaryWeightedForestInput G h requests
    let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    encodeSteinerUnaryForestWeightedStartup prepared.prices prepared.paid flags =
      (steinerUnaryForestCardinalityAnswer h n).map (steinerForestWeightedStartupSymbol ∘ steinerWeightedSharedTraceFieldSymbol)++
        steinerForestWeightedStartupBoundary::(steinerUnaryForestPriceFieldsAnswer h graph).map Sum.inr := by
  dsimp only
  rw [steinerUnaryForestPriceFieldsAnswer_requests h graph requests]
  simp only [encodeSteinerUnaryForestWeightedStartup,steinerUnaryForestCardinalityAnswer,encodeSteinerUnaryArcEnumerationInput,
    List.map_replicate,startupTallies]
  rfl

/-- The fixed prefix is the weighted native trace with an empty request list, followed by the exact flags. -/
theorem steinerUnaryForestWeightedStartupAnswer_graph {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (requests : List (Fin n × Fin n)) :
    let G := graph.toFinset
    let prepared := steinerUnaryWeightedForestInput G h requests
    let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    steinerUnaryForestWeightedStartupAnswer prepared.prices prepared.paid flags =
      (encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid []).map steinerForestWeightedStartupSymbol++
        steinerForestWeightedStartupBoundary::flags.map
          (fun flag => steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some flag))) := rfl

end OnlineReachabilityPreservers
