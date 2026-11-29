import OnlineReachabilityPreservers.SteinerUnaryForestWeightsMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedForestInput

/-! Produce the exact weighted startup, paid keys and free flags from classified forest weights. -/

namespace OnlineReachabilityPreservers

open Finset StateTransition Turing Turing.TM2.Stmt

private def positiveForestPrice (weight : Option ℕ) : Option ℕ :=
  weight.filter (fun value => decide (0 < value))

/-- Keep every price key and supply a cost only for a positively weighted copied edge. -/
def steinerForestPositivePriceRows {N : ℕ} (rows : List ((Fin N × Fin N) × Option ℕ)) :
    List ((Fin N × Fin N) × Option ℕ) :=
  rows.map fun row => (row.1,positiveForestPrice row.2)

/-- The paid edge list retains the key order of the complete classified table. -/
def steinerForestPositivePriceKeys {N : ℕ} (rows : List ((Fin N × Fin N) × Option ℕ)) : List (Fin N × Fin N) :=
  (rows.filter fun row => (positiveForestPrice row.2).isSome).map Prod.fst

/-- The Boolean column marks intrinsic free links in canonical key order. -/
def steinerForestZeroPriceFlags {N : ℕ} (rows : List ((Fin N × Fin N) × Option ℕ)) : List Bool :=
  rows.map fun row => decide (row.2 = some 0)

private theorem positiveForestPrice_typed {n h : ℕ} (G : Arcs (Fin n))
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    positiveForestPrice (if arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy)
      then some (forestNetworkWeight G arc) else none) =
      if arc ∈ forestNetworkPriced G (heightForest G h) then some (forestNetworkWeight G arc) else none := by
  rw [← forestMetricArcPriceFromHops_refines G (fun e => hops G e.1 e.2) (fun _ => rfl) arc]
  exact forestMetricArcPaidPrice_refines G (fun e => hops G e.1 e.2) (fun _ => rfl) arc

private theorem forestPriceTablePaid_iff {n h : ℕ} (G : Arcs (Fin n)) (requests : List (Fin n × Fin n))
    (key : Fin (steinerForestNetworkSize n h) × Fin (steinerForestNetworkSize n h)) :
    let labels := steinerForestNetworkIndex n h
    key ∈ (steinerUnaryWeightedForestInput G h requests).paid ↔
      (labels.symm key.1,labels.symm key.2) ∈ forestNetworkPriced G (heightForest G h) := by
  rw [← List.mem_toFinset,steinerUnaryWeightedForestInput_paid]
  exact mem_map_equiv

/-- The classified table's positive prices are exactly the weighted solver's ordered unary input prices. -/
theorem steinerForestOrderedCopiedWeights_prices {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    steinerForestPositivePriceRows (steinerForestOrderedCopiedWeights G h) =
      (steinerUnaryWeightedForestInput G h requests).prices := by
  let labels := steinerForestNetworkIndex n h
  let prepared := steinerUnaryWeightedForestInput G h requests
  change steinerForestPositivePriceRows (steinerForestOrderedCopiedWeights G h) =
    steinerWeightedPricePackets prepared.paid (relabelArcValues labels (forestNetworkWeight G))
      (steinerAllArcQueries (steinerForestNetworkSize n h))
  simp only [steinerForestPositivePriceRows,steinerForestOrderedCopiedWeights,steinerWeightedPricePackets,List.map_map]
  apply congrArg (List.map · (steinerAllArcQueries (steinerForestNetworkSize n h)))
  funext key
  let arc := (labels.symm key.1,labels.symm key.2)
  change (key,positiveForestPrice (if arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy)
    then some (forestNetworkWeight G arc) else none)) =
    (key,if key ∈ prepared.paid then some (forestNetworkWeight G arc) else none)
  have paid := forestPriceTablePaid_iff (h := h) G requests key
  change key ∈ prepared.paid ↔ arc ∈ forestNetworkPriced G (heightForest G h) at paid
  rw [positiveForestPrice_typed]
  by_cases present : key ∈ prepared.paid
  · simp [present,paid.mp present]
  · have absent : arc ∉ forestNetworkPriced G (heightForest G h) := fun hit => present (paid.mpr hit)
    simp [present,absent]

/-- Keeping exactly the positive keys gives the existing weighted solver's paid rows in their original order. -/
theorem steinerForestOrderedCopiedWeights_paid {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    steinerForestPositivePriceKeys (steinerForestOrderedCopiedWeights G h) =
      (steinerUnaryWeightedForestInput G h requests).paid := by
  let labels := steinerForestNetworkIndex n h
  let keys := steinerAllArcQueries (steinerForestNetworkSize n h)
  let paid := (forestNetworkPriced G (heightForest G h)).map (labels.prodCongr labels).toEmbedding
  change steinerForestPositivePriceKeys (steinerForestOrderedCopiedWeights G h) = keys.filter (fun e => decide (e ∈ paid))
  simp only [steinerForestPositivePriceKeys,steinerForestOrderedCopiedWeights,List.filter_map,List.map_map]
  change (keys.filter _).map id = keys.filter _
  rw [List.map_id]
  apply List.filter_congr
  intro key _
  let arc := (labels.symm key.1,labels.symm key.2)
  change (positiveForestPrice (if arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy)
    then some (forestNetworkWeight G arc) else none)).isSome = decide (key ∈ paid)
  have membership : key ∈ paid ↔ arc ∈ forestNetworkPriced G (heightForest G h) := mem_map_equiv
  rw [positiveForestPrice_typed]
  by_cases present : key ∈ paid
  · simp [present,membership.mp present]
  · have absent : arc ∉ forestNetworkPriced G (heightForest G h) := fun hit => present (membership.mpr hit)
    simp [present,absent]

/-- Exactly the zero-weight copied links give true in the intrinsic free column. -/
theorem steinerForestOrderedCopiedWeights_zero {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h) =
      (steinerAllArcQueries (steinerForestNetworkSize n h)).map (fun key =>
        let labels := steinerForestNetworkIndex n h
        decide ((labels.symm key.1,labels.symm key.2) ∈ forestNetworkZero G h)) := by
  simp only [steinerForestZeroPriceFlags,steinerForestOrderedCopiedWeights,List.map_map]
  apply congrArg (List.map · (steinerAllArcQueries (steinerForestNetworkSize n h)))
  funext key
  let labels := steinerForestNetworkIndex n h
  let arc := (labels.symm key.1,labels.symm key.2)
  change decide ((if arc ∈ (heightForest G h).map (forestNetworkCopy.prodMap forestNetworkCopy)
    then some (forestNetworkWeight G arc) else none) = some 0) = decide (arc ∈ forestNetworkZero G h)
  rw [← forestMetricArcPriceFromHops_refines G (fun e => hops G e.1 e.2) (fun _ => rfl) arc]
  have free := forestMetricArcFreePrice_refines G (fun e => hops G e.1 e.2) (fun _ => rfl) arc
  by_cases present : arc ∈ forestNetworkZero G h
  · simp [present,free.mpr present]
  · have different : forestMetricArcPriceFromHops (fun e => hops G e.1 e.2) arc ≠ some 0 :=
      fun zero => present (free.mp zero)
    simp [present,different]

/-- Keep the input price alphabet, weighted startup and suffix fields, and zero flags disjoint. -/
abbrev SteinerForestPriceTableSymbol :=
  Unit ⊕ (SteinerForestPriceFramesSymbol ⊕ (SteinerWeightedBootSymbol ⊕ Bool))

private abbrev ForestTableSymbol := SteinerForestPriceTableSymbol
private instance : DecidableEq ForestTableSymbol := by
  haveI : DecidableEq SteinerForestPriceFramesSymbol :=
    inferInstanceAs (DecidableEq (Unit ⊕ SteinerForestArcPriceSymbol))
  haveI : DecidableEq SteinerWeightedBootSymbol :=
    inferInstanceAs (DecidableEq (Unit ⊕ (SteinerAlignmentSymbol ⊕ Option Bool)))
  unfold ForestTableSymbol SteinerForestPriceTableSymbol
  infer_instance

private def forestTableBoundary : ForestTableSymbol := .inl ()
/-- Preserve the classified price symbol inside the combined table alphabet. -/
def steinerForestPriceTableInputSymbol (symbol : SteinerForestPriceFramesSymbol) : SteinerForestPriceTableSymbol :=
  .inr (.inl symbol)
private abbrev forestTableInput := steinerForestPriceTableInputSymbol
private def forestTableWeighted (symbol : SteinerWeightedBootSymbol) : ForestTableSymbol := .inr (.inr (.inl symbol))
private def forestTableFlag (bit : Bool) : ForestTableSymbol := .inr (.inr (.inr bit))
/-- Tag an original unary pair-row symbol for the table preparer. -/
def steinerForestPriceTableRankSymbol (symbol : Option Bool) : SteinerForestPriceTableSymbol :=
  steinerForestPriceTableInputSymbol (steinerForestPriceFramesRowSymbol symbol)
private abbrev forestTableRank := steinerForestPriceTableRankSymbol
private def forestTableKeyTally : ForestTableSymbol := forestTableRank (some true)
private def forestTableKeyEnd : ForestTableSymbol := forestTableRank none
private def forestTableValue (symbol : SteinerUnaryCappedRowsSymbol) : ForestTableSymbol :=
  forestTableInput (.inr (.inr (.inr symbol)))
private def forestTablePriceEnd : ForestTableSymbol := forestTableInput (.inl ())
private def forestTableAbsentMark : ForestTableSymbol := forestTableValue (.inl false)
private def forestTableZeroMark : ForestTableSymbol := forestTableValue (.inl true)
private def forestTablePaidMark : ForestTableSymbol := forestTableValue (.inr (some false))
private def forestTablePriceTally : ForestTableSymbol := forestTableValue (.inr (some true))
private def forestTableBoot (symbol : SteinerAlignmentSymbol) : ForestTableSymbol :=
  forestTableWeighted (.inr (.inl symbol))
private def forestTablePaidKey (symbol : Option Bool) : ForestTableSymbol :=
  forestTableWeighted (.inr (.inr symbol))

private inductive ForestTableClass where
  | absent | zero | paid
  deriving DecidableEq

private instance : Fintype ForestTableClass where
  elems := {.absent,.zero,.paid}
  complete kind := by cases kind <;> decide

private def forestTableClass : Option ℕ → ForestTableClass
  | none => .absent
  | some 0 => .zero
  | some (_+1) => .paid

private def forestTableBootKey (ranks : ℕ × ℕ) : List ForestTableSymbol :=
  (encodeSteinerUnaryArcRows [ranks]).map (fun s => forestTableBoot (.inl s))

private def forestTableCostSuffix (weight : Option ℕ) : List ForestTableSymbol :=
  match weight with
  | none | some 0 => [forestTableBoot (.inr (false,true)),forestTableBoot (.inr (true,true))]
  | some (value+1) => forestTableBoot (.inr (true,false))::
    (List.replicate (value+1) (forestTableBoot (.inl (some true)))++
      [forestTableBoot (.inl none),forestTableBoot (.inr (true,true))])

private def forestTableBootRow (row : (ℕ × ℕ) × Option ℕ) : List ForestTableSymbol :=
  forestTableBootKey row.1++forestTableCostSuffix row.2

private def forestTablePaidRow (row : (ℕ × ℕ) × Option ℕ) : List ForestTableSymbol :=
  if forestTableClass row.2 = .paid then (encodeSteinerUnaryArcRows [row.1]).map forestTablePaidKey else []

private def forestTableRanks (rows : List ((ℕ × ℕ) × Option ℕ)) : List ForestTableSymbol :=
  (encodeSteinerUnaryArcRows (rows.map Prod.fst)).map forestTableRank

private def forestTableValues (rows : List ((ℕ × ℕ) × Option ℕ)) : List ForestTableSymbol :=
  (encodeSteinerUnaryForestWeightValues (rows.map Prod.snd)).map forestTableInput

private def forestTableFlags (rows : List ((ℕ × ℕ) × Option ℕ)) : List ForestTableSymbol :=
  rows.map fun row => forestTableFlag (decide (row.2 = some 0))

/-- Supply the ordered rank pairs and their classified weights as two consecutive words. -/
def encodeSteinerUnaryForestPriceTable (rows : List ((ℕ × ℕ) × Option ℕ)) : List ForestTableSymbol :=
  forestTableRanks rows++forestTableBoundary::forestTableValues rows

/-- Store the exact boot rows, paid keys and intrinsic zero flags in order. -/
def steinerUnaryForestPriceTableAnswer (rows : List ((ℕ × ℕ) × Option ℕ)) : List ForestTableSymbol :=
  rows.flatMap forestTableBootRow++forestTableBoundary::
    (rows.flatMap forestTablePaidRow++forestTableBoundary::forestTableFlags rows)

private inductive ForestTableSide where
  | source | target
  deriving DecidableEq

private instance : Fintype ForestTableSide where
  elems := {.source,.target}
  complete side := by cases side <;> decide

private inductive ForestTableLabel where
  | readKeys | restoreKeys | next | key (side : ForestTableSide) (kind : ForestTableClass)
  | cost (kind : ForestTableClass) | paidTail | outputFlags | outputPaid | outputBoot
  deriving Fintype

private abbrev ForestTableRegister := Option ForestTableSymbol
private abbrev ForestTableTapes := Fin 7 → List ForestTableSymbol
private abbrev ForestTableCode := StackMachineTag.Program (Fin 7) ForestTableSymbol ForestTableLabel ForestTableRegister

private def forestTableGoto (state : ForestTableLabel) : ForestTableCode :=
  load (fun _ => none) (goto fun _ => state)

private def forestTablePush (slot : Fin 7) (symbol : ForestTableSymbol) (next : ForestTableCode) : ForestTableCode :=
  push slot (fun _ => symbol) next

private def forestTableRead (slot : Fin 7) (next : ForestTableCode) : ForestTableCode :=
  pop slot (fun _ seen => seen) next

private def forestTableMove (source destination : Fin 7) (apart : source ≠ destination)
    (delimiter : Option ForestTableSymbol) (insert : List ForestTableSymbol)
    (again : ForestTableLabel) (after : Option ForestTableLabel) :
    StackPrefixMove (Fin 7) ForestTableSymbol ForestTableLabel ForestTableRegister where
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

private def forestTableReadKeys := forestTableMove 0 1 (by decide) (some forestTableBoundary) [] .readKeys (some .restoreKeys)
private def forestTableRestoreKeys := forestTableMove 1 2 (by decide) none [] .restoreKeys (some .next)
private def forestTableOutFlags := forestTableMove 5 6 (by decide) none [forestTableBoundary] .outputFlags (some .outputPaid)
private def forestTableOutPaid := forestTableMove 4 6 (by decide) none [forestTableBoundary] .outputPaid (some .outputBoot)
private def forestTableOutBoot := forestTableMove 3 6 (by decide) none [] .outputBoot none

private def forestTableStart (kind : ForestTableClass) : ForestTableCode :=
  forestTablePush 5 (forestTableFlag (decide (kind = .zero))) (forestTableGoto (.key .source kind))

private def forestTableWriteKey (kind : ForestTableClass) (symbol : Option Bool) (after : ForestTableLabel) : ForestTableCode :=
  forestTablePush 3 (forestTableBoot (.inl symbol)) <|
    if kind = .paid then forestTablePush 4 (forestTablePaidKey symbol) (forestTableGoto after) else forestTableGoto after

private def forestTableAfterKey (side : ForestTableSide) (kind : ForestTableClass) : ForestTableLabel :=
  match side with
  | .source => .key .target kind
  | .target => .cost kind

private def forestTableProgram : ForestTableLabel → ForestTableCode
  | .readKeys => forestTableReadKeys.code
  | .restoreKeys => forestTableRestoreKeys.code
  | .next => forestTableRead 0 <| branch Option.isSome
      (branch (· == some forestTablePaidMark) (forestTableStart .paid)
        (branch (· == some forestTableZeroMark) (forestTableStart .zero) (forestTableStart .absent)))
      (forestTableGoto .outputFlags)
  | .key side kind => forestTableRead 2 <| branch (· == some forestTableKeyTally)
      (forestTableWriteKey kind (some true) (.key side kind))
      (forestTableWriteKey kind none (forestTableAfterKey side kind))
  | .cost .paid => forestTablePush 3 (forestTableBoot (.inr (true,false))) (forestTableGoto .paidTail)
  | .cost .absent | .cost .zero => forestTableRead 0 <|
      forestTablePush 3 (forestTableBoot (.inr (false,true)))
        (forestTablePush 3 (forestTableBoot (.inr (true,true))) (forestTableGoto .next))
  | .paidTail => forestTableRead 0 <| branch (· == some forestTablePriceTally)
      (forestTablePush 3 (forestTableBoot (.inl (some true))) (forestTableGoto .paidTail))
      (forestTablePush 3 (forestTableBoot (.inl none)) <|
        forestTablePush 3 (forestTableBoot (.inr (true,true))) (forestTableGoto .next))
  | .outputFlags => forestTableOutFlags.code
  | .outputPaid => forestTableOutPaid.code
  | .outputBoot => forestTableOutBoot.code

/-- Copy the keys while consuming the corresponding price class and value. -/
abbrev steinerUnaryForestPriceTableMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 6
  Γ _ := ForestTableSymbol
  Λ := ForestTableLabel
  σ := ForestTableRegister
  m := forestTableProgram
  main := .readKeys
  initialState := none

private structure ForestTableWords where
  raw : List ForestTableSymbol := []
  scratch : List ForestTableSymbol := []
  keys : List ForestTableSymbol := []
  boot : List ForestTableSymbol := []
  paid : List ForestTableSymbol := []
  flags : List ForestTableSymbol := []
  output : List ForestTableSymbol := []

private def forestTableTapes (words : ForestTableWords) : ForestTableTapes :=
  ![words.raw,words.scratch,words.keys,words.boot,words.paid,words.flags,words.output]

private def forestTableCfg (state : Option ForestTableLabel) (words : ForestTableWords) : steinerUnaryForestPriceTableMachine.Cfg :=
  ⟨state,none,forestTableTapes words⟩

private abbrev ForestTableRun (a b : steinerUnaryForestPriceTableMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestPriceTableMachine.step a (some b) clock

private def forestTableOne {a b : steinerUnaryForestPriceTableMachine.Cfg}
    (step : steinerUnaryForestPriceTableMachine.step a = some b) : ForestTableRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def forestTableThen {a b c : steinerUnaryForestPriceTableMachine.Cfg} {x y : ℕ}
    (first : ForestTableRun a b x) (next : ForestTableRun b c y) : ForestTableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private abbrev forestTableExecuted (label : ForestTableLabel) (w : ForestTableWords) :=
  TM2.stepAux (forestTableProgram label) none (forestTableTapes w)

private theorem forestTableStep {label : ForestTableLabel} {state : Option ForestTableLabel} {w w' : ForestTableWords}
    (next : (forestTableExecuted label w).l = state) (register : (forestTableExecuted label w).var = none)
    (raw : (forestTableExecuted label w).stk 0 = w'.raw)
    (scratch : (forestTableExecuted label w).stk 1 = w'.scratch)
    (keys : (forestTableExecuted label w).stk 2 = w'.keys)
    (boot : (forestTableExecuted label w).stk 3 = w'.boot)
    (paid : (forestTableExecuted label w).stk 4 = w'.paid)
    (flags : (forestTableExecuted label w).stk 5 = w'.flags)
    (output : (forestTableExecuted label w).stk 6 = w'.output) :
    steinerUnaryForestPriceTableMachine.step (forestTableCfg (some label) w) = some (forestTableCfg state w') := by
  change some (forestTableExecuted label w) = _
  apply congrArg some
  rcases result : forestTableExecuted label w with ⟨lab,reg,stk⟩
  rw [result] at next register raw scratch keys boot paid flags output
  change lab = state at next
  change reg = none at register
  subst lab
  subst reg
  apply congrArg (fun tapes : ForestTableTapes => (⟨state,none,tapes⟩ : steinerUnaryForestPriceTableMachine.Cfg))
  funext slot
  fin_cases slot <;> first | exact raw | exact scratch | exact keys | exact boot | exact paid | exact flags | exact output

private theorem forestTableInit (word : List ForestTableSymbol) :
    initList steinerUnaryForestPriceTableMachine word = forestTableCfg (some .readKeys) {raw := word} := by
  apply congrArg (fun stk : ForestTableTapes => (⟨some .readKeys,none,stk⟩ : steinerUnaryForestPriceTableMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem forestTableHalt (word : List ForestTableSymbol) :
    haltList steinerUnaryForestPriceTableMachine word = forestTableCfg none {output := word} := by
  apply congrArg (fun stk : ForestTableTapes => (⟨none,none,stk⟩ : steinerUnaryForestPriceTableMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def forestTablePrepare (ranks values : List ForestTableSymbol)
    (allowed : ∀ symbol ∈ ranks, forestTableReadKeys.accept (some symbol) = true) :
    ForestTableRun (forestTableCfg (some .readKeys) {raw := ranks++forestTableBoundary::values})
      (forestTableCfg (some .next) {raw := values,keys := ranks}) (2*ranks.length+2) := by
  let initial := forestTableTapes {raw := ranks++forestTableBoundary::values}
  let middle := forestTableTapes {raw := values,scratch := ranks.reverse}
  have read := forestTableReadKeys.run (host := forestTableProgram) rfl ranks (forestTableBoundary::values) initial rfl allowed rfl
  have readTapes : forestTableReadKeys.afterTapes ranks (forestTableBoundary::values) initial = middle := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestTableReadKeys,forestTableMove,forestTableTapes,initial,middle]
  rw [readTapes] at read
  have restore := forestTableRestoreKeys.runAll (host := forestTableProgram) rfl ranks.reverse middle rfl rfl
  have restored : forestTableRestoreKeys.afterTapes ranks.reverse [] middle = forestTableTapes {raw := values,keys := ranks} := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestTableRestoreKeys,forestTableMove,forestTableTapes,middle]
  rw [restored,List.length_reverse] at restore
  have both := forestTableThen read restore
  change ForestTableRun (forestTableCfg (some .readKeys) {raw := ranks++forestTableBoundary::values})
    (forestTableCfg (some .next) {raw := values,keys := ranks}) (ranks.length+1+(ranks.length+1)) at both
  simpa only [show ranks.length+1+(ranks.length+1) = 2*ranks.length+2 by omega] using both

private def forestTableKeyUnary (count : ℕ) : List ForestTableSymbol := List.replicate count forestTableKeyTally
private def forestTableField (count : ℕ) : List (Option Bool) := List.replicate count (some true)++[none]

private theorem forestTableFields (a b : ℕ) :
    encodeSteinerUnaryArcRows [(a,b)] = forestTableField a++forestTableField b := by
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [forestTableField,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem forestTableRanks_cons (a b : ℕ) (weight : Option ℕ) (rows : List ((ℕ × ℕ) × Option ℕ)) :
    forestTableRanks (((a,b),weight)::rows) = forestTableKeyUnary a++forestTableKeyEnd::
      (forestTableKeyUnary b++forestTableKeyEnd::forestTableRanks rows) := by
  simp only [forestTableRanks,List.map_cons,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,
    forestTableKeyUnary,forestTableKeyTally,forestTableKeyEnd]

private def forestTablePriceHead : Option ℕ → ForestTableSymbol
  | none => forestTableAbsentMark
  | some 0 => forestTableZeroMark
  | some (_+1) => forestTablePaidMark

private def forestTablePriceDigits : Option ℕ → List ForestTableSymbol
  | none | some 0 => []
  | some (count+1) => List.replicate (count+1) forestTablePriceTally

private theorem forestTableValues_cons (key : ℕ × ℕ) (weight : Option ℕ) (rows : List ((ℕ × ℕ) × Option ℕ)) :
    forestTableValues ((key,weight)::rows) = forestTablePriceHead weight::
      (forestTablePriceDigits weight++forestTablePriceEnd::forestTableValues rows) := by
  cases weight with
  | none => rfl
  | some price =>
    cases price with
    | zero => rfl
    | succ cost =>
      simp only [forestTableValues,List.map_cons,encodeSteinerUnaryForestWeightValues,List.flatMap_cons,
        encodeSteinerUnaryMetricPriceResult,forestTablePriceHead,forestTablePriceDigits,List.map_append,List.map_cons,
        forestTablePaidMark,forestTableValue,forestTablePriceEnd,List.cons_append,List.append_assoc,List.nil_append]
      change _::(((List.replicate (cost+1) (Sum.inr (some true) : SteinerUnaryCappedRowsSymbol)).map _).map
        forestTableInput++_) = _
      simp only [List.map_replicate,forestTablePriceTally,forestTableValue]

private def forestTableKeyWritten (words : ForestTableWords) (kind : ForestTableClass) (symbols : List (Option Bool)) :
    ForestTableWords :=
  {words with
    boot := (symbols.map (fun s => forestTableBoot (.inl s))).reverse++words.boot
    paid := if kind = .paid then (symbols.map forestTablePaidKey).reverse++words.paid else words.paid}

private theorem forestTableKeyWritten_append (words : ForestTableWords) (kind : ForestTableClass)
    (first second : List (Option Bool)) :
    forestTableKeyWritten (forestTableKeyWritten words kind first) kind second =
      forestTableKeyWritten words kind (first++second) := by
  cases kind <;> simp [forestTableKeyWritten,List.map_append,List.reverse_append,List.append_assoc]

private def forestTableScanOne (side : ForestTableSide) (kind : ForestTableClass) (tally : Bool)
    (rest : List ForestTableSymbol) (words : ForestTableWords) :
    let symbol := if tally then some true else none
    let nextState := if tally then ForestTableLabel.key side kind else forestTableAfterKey side kind
    ForestTableRun (forestTableCfg (some (.key side kind)) {words with keys := forestTableRank symbol::rest})
      (forestTableCfg (some nextState) (forestTableKeyWritten {words with keys := rest} kind [symbol])) 1 := by
  cases side <;> cases kind <;> cases tally <;> (apply forestTableOne; apply forestTableStep <;> rfl)

private def forestTableCopyField (side : ForestTableSide) (kind : ForestTableClass) (count : ℕ)
    (rest : List ForestTableSymbol) (words : ForestTableWords) :
    ForestTableRun (forestTableCfg (some (.key side kind)) {words with keys := forestTableKeyUnary count++forestTableKeyEnd::rest})
      (forestTableCfg (some (forestTableAfterKey side kind)) (forestTableKeyWritten {words with keys := rest} kind
        (forestTableField count))) (count+1) := by
  induction count generalizing words with
  | zero => exact forestTableScanOne side kind false rest words
  | succ count ih =>
    let tail := forestTableKeyUnary count++forestTableKeyEnd::rest
    have one := forestTableScanOne side kind true tail words
    have later := ih (forestTableKeyWritten words kind [some true])
    change ForestTableRun (forestTableCfg (some (.key side kind))
        (forestTableKeyWritten {words with keys := tail} kind [some true]))
      (forestTableCfg (some (forestTableAfterKey side kind))
        (forestTableKeyWritten (forestTableKeyWritten {words with keys := rest} kind [some true]) kind (forestTableField count)))
      (count+1) at later
    rw [forestTableKeyWritten_append] at later
    have both := forestTableThen one later
    simpa only [forestTableKeyUnary,forestTableKeyTally,List.replicate_succ,List.cons_append,tail,
      forestTableField,List.nil_append,ite_true,Nat.add_comm] using both

private def forestTableStartRow (weight : Option ℕ) (rest : List ForestTableSymbol) (words : ForestTableWords) :
    ForestTableRun (forestTableCfg (some .next) {words with raw := forestTablePriceHead weight::rest})
      (forestTableCfg (some (.key .source (forestTableClass weight)))
        {words with raw := rest,flags := forestTableFlag (decide (weight = some 0))::words.flags}) 1 := by
  cases weight with
  | none => apply forestTableOne; apply forestTableStep <;> rfl
  | some price => cases price <;> (apply forestTableOne; apply forestTableStep <;> rfl)

private def forestTableWritePaid (count : ℕ) (rest : List ForestTableSymbol) (words : ForestTableWords) :
    ForestTableRun (forestTableCfg (some .paidTail)
        {words with raw := List.replicate count forestTablePriceTally++forestTablePriceEnd::rest})
      (forestTableCfg (some .next) {words with
        raw := rest
        boot := forestTableBoot (.inr (true,true))::forestTableBoot (.inl none)::
          (List.replicate count (forestTableBoot (.inl (some true)))++words.boot)}) (count+1) := by
  induction count generalizing words with
  | zero => apply forestTableOne; apply forestTableStep <;> rfl
  | succ count ih =>
    let tail := List.replicate count forestTablePriceTally++forestTablePriceEnd::rest
    let updated : ForestTableWords := {words with boot := forestTableBoot (.inl (some true))::words.boot}
    have one : ForestTableRun (forestTableCfg (some .paidTail) {words with raw := forestTablePriceTally::tail})
        (forestTableCfg (some .paidTail) {updated with raw := tail}) 1 := by
      apply forestTableOne
      apply forestTableStep <;> rfl
    have all := forestTableThen one (ih updated)
    have digits : List.replicate count (forestTableBoot (.inl (some true)))++
        forestTableBoot (.inl (some true))::words.boot =
        List.replicate (count+1) (forestTableBoot (.inl (some true)))++words.boot := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    simp only [updated] at all
    rw [digits] at all
    simpa only [tail,Nat.add_comm,show List.replicate (count+1) forestTablePriceTally++forestTablePriceEnd::rest =
      forestTablePriceTally::(List.replicate count forestTablePriceTally++forestTablePriceEnd::rest) by rfl] using all

private def forestTableWriteCost (weight : Option ℕ) (rest : List ForestTableSymbol) (words : ForestTableWords) :
    ForestTableRun (forestTableCfg (some (.cost (forestTableClass weight)))
        {words with raw := forestTablePriceDigits weight++forestTablePriceEnd::rest})
      (forestTableCfg (some .next) {words with raw := rest,boot := (forestTableCostSuffix weight).reverse++words.boot})
      ((forestTablePriceDigits weight).length+1+(if forestTableClass weight = .paid then 1 else 0)) := by
  cases weight with
  | none => apply forestTableOne; apply forestTableStep <;> rfl
  | some price =>
    cases price with
    | zero => apply forestTableOne; apply forestTableStep <;> rfl
    | succ count =>
      let raw := List.replicate (count+1) forestTablePriceTally++forestTablePriceEnd::rest
      let marked : ForestTableWords := {words with boot := forestTableBoot (.inr (true,false))::words.boot}
      have mark : ForestTableRun (forestTableCfg (some (.cost .paid)) {words with raw := raw})
          (forestTableCfg (some .paidTail) {marked with raw := raw}) 1 := by
        apply forestTableOne
        apply forestTableStep <;> rfl
      have full := forestTableThen mark (forestTableWritePaid (count+1) rest marked)
      simpa only [forestTableClass,forestTablePriceDigits,forestTableCostSuffix,List.length_replicate,raw,marked,ite_true,
        List.reverse_cons,List.reverse_append,List.reverse_nil,List.reverse_replicate,List.append_assoc,List.singleton_append,
        List.cons_append,List.nil_append,Nat.add_comm] using full

private def forestTableOneRow (a b : ℕ) (weight : Option ℕ) (keyRest valueRest : List ForestTableSymbol)
    (words : ForestTableWords) :
    ForestTableRun (forestTableCfg (some .next)
        {words with
          raw := forestTablePriceHead weight::(forestTablePriceDigits weight++forestTablePriceEnd::valueRest)
          keys := forestTableKeyUnary a++forestTableKeyEnd::(forestTableKeyUnary b++forestTableKeyEnd::keyRest)})
      (forestTableCfg (some .next)
        {words with
          raw := valueRest
          keys := keyRest
          boot := (forestTableBootRow ((a,b),weight)).reverse++words.boot
          paid := (forestTablePaidRow ((a,b),weight)).reverse++words.paid
          flags := forestTableFlag (decide (weight = some 0))::words.flags})
      (a+b+(forestTablePriceDigits weight).length+5) := by
  let kind := forestTableClass weight
  let values := forestTablePriceDigits weight++forestTablePriceEnd::valueRest
  let keys := forestTableKeyUnary b++forestTableKeyEnd::keyRest
  let initial : ForestTableWords := {words with keys := forestTableKeyUnary a++forestTableKeyEnd::keys}
  let started : ForestTableWords := {initial with
    raw := values
    flags := forestTableFlag (decide (weight = some 0))::words.flags}
  let source := forestTableKeyWritten started kind (forestTableField a)
  let both := forestTableKeyWritten {started with keys := keyRest} kind (forestTableField a++forestTableField b)
  have start := forestTableStartRow weight values initial
  have readSource := forestTableCopyField .source kind a keys started
  have readTarget := forestTableCopyField .target kind b keyRest source
  change ForestTableRun (forestTableCfg (some (.key .target kind)) {source with keys := keys})
    (forestTableCfg (some (.cost kind)) (forestTableKeyWritten
      (forestTableKeyWritten {started with keys := keyRest} kind (forestTableField a)) kind (forestTableField b)))
    (b+1) at readTarget
  rw [forestTableKeyWritten_append] at readTarget
  have writeCost := forestTableWriteCost weight valueRest both
  have run := forestTableThen (forestTableThen (forestTableThen start readSource) readTarget) writeCost
  have boot : (forestTableCostSuffix weight).reverse++both.boot =
      (forestTableBootRow ((a,b),weight)).reverse++words.boot := by
    simp only [both,forestTableKeyWritten,forestTableBootRow,forestTableBootKey,forestTableFields,
      List.reverse_append,List.append_assoc,started,initial]
  have paid : both.paid = (forestTablePaidRow ((a,b),weight)).reverse++words.paid := by
    by_cases active : kind = .paid <;>
      simp [both,forestTableKeyWritten,forestTablePaidRow,forestTableFields,← show kind = forestTableClass weight from rfl,
        active,started,initial]
  change ForestTableRun (forestTableCfg (some .next) {initial with raw := forestTablePriceHead weight::values})
    (forestTableCfg (some .next) {both with raw := valueRest,boot := (forestTableCostSuffix weight).reverse++both.boot})
    (1+(a+1)+(b+1)+((forestTablePriceDigits weight).length+1+(if kind = .paid then 1 else 0))) at run
  rw [boot] at run
  have done : {both with raw := valueRest,boot := (forestTableBootRow ((a,b),weight)).reverse++words.boot} =
      {words with
        raw := valueRest
        keys := keyRest
        boot := (forestTableBootRow ((a,b),weight)).reverse++words.boot
        paid := (forestTablePaidRow ((a,b),weight)).reverse++words.paid
        flags := forestTableFlag (decide (weight = some 0))::words.flags} := by
    change {words with
        raw := valueRest
        keys := keyRest
        boot := (forestTableBootRow ((a,b),weight)).reverse++words.boot
        paid := both.paid
        flags := forestTableFlag (decide (weight = some 0))::words.flags} = _
    rw [paid]
  rw [done] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  split <;> omega

private def forestTableRowsRun (rows : List ((ℕ × ℕ) × Option ℕ)) (words : ForestTableWords) :
    ForestTableRun (forestTableCfg (some .next) {words with raw := forestTableValues rows,keys := forestTableRanks rows})
      (forestTableCfg (some .outputFlags)
        {words with
          raw := []
          keys := []
          boot := (rows.flatMap forestTableBootRow).reverse++words.boot
          paid := (rows.flatMap forestTablePaidRow).reverse++words.paid
          flags := (forestTableFlags rows).reverse++words.flags})
      ((forestTableRanks rows).length+(forestTableValues rows).length+rows.length+1) := by
  induction rows generalizing words with
  | nil => apply forestTableOne; apply forestTableStep <;> rfl
  | cons row rows ih =>
    obtain ⟨⟨a,b⟩,weight⟩ := row
    let next : ForestTableWords := {words with
      boot := (forestTableBootRow ((a,b),weight)).reverse++words.boot
      paid := (forestTablePaidRow ((a,b),weight)).reverse++words.paid
      flags := forestTableFlag (decide (weight = some 0))::words.flags}
    have one := forestTableOneRow a b weight (forestTableRanks rows) (forestTableValues rows) words
    have more := ih next
    have run := forestTableThen one more
    rw [forestTableRanks_cons,forestTableValues_cons]
    simp only [List.flatMap_cons,List.reverse_append,List.append_assoc,forestTableFlags,List.map_cons,List.reverse_cons,
      List.singleton_append]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [List.length_append,List.length_cons,forestTableKeyUnary,List.length_replicate]
    omega

private def forestTableOutputRun (boot paid flags : List ForestTableSymbol) :
    ForestTableRun (forestTableCfg (some .outputFlags) {boot := boot.reverse,paid := paid.reverse,flags := flags.reverse})
      (forestTableCfg none {output := boot++forestTableBoundary::(paid++forestTableBoundary::flags)})
      (boot.length+paid.length+flags.length+3) := by
  let first : ForestTableWords := {boot := boot.reverse,paid := paid.reverse,flags := flags.reverse}
  let second : ForestTableWords := {boot := boot.reverse,paid := paid.reverse,output := forestTableBoundary::flags}
  let third : ForestTableWords := {boot := boot.reverse,output := forestTableBoundary::(paid++forestTableBoundary::flags)}
  let last : ForestTableWords := {output := boot++forestTableBoundary::(paid++forestTableBoundary::flags)}
  have zeros := forestTableOutFlags.runAll (host := forestTableProgram) rfl flags.reverse (forestTableTapes first) rfl rfl
  have zeroTapes : forestTableOutFlags.afterTapes flags.reverse [] (forestTableTapes first) = forestTableTapes second := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestTableOutFlags,forestTableMove,first,second,forestTableTapes]
  rw [zeroTapes,List.length_reverse] at zeros
  have positives := forestTableOutPaid.runAll (host := forestTableProgram) rfl paid.reverse (forestTableTapes second) rfl rfl
  have paidTapes : forestTableOutPaid.afterTapes paid.reverse [] (forestTableTapes second) = forestTableTapes third := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestTableOutPaid,forestTableMove,second,third,forestTableTapes]
  rw [paidTapes,List.length_reverse] at positives
  have costs := forestTableOutBoot.runAll (host := forestTableProgram) rfl boot.reverse (forestTableTapes third) rfl rfl
  have costTapes : forestTableOutBoot.afterTapes boot.reverse [] (forestTableTapes third) = forestTableTapes last := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestTableOutBoot,forestTableMove,third,last,forestTableTapes]
  rw [costTapes,List.length_reverse] at costs
  have all := forestTableThen (forestTableThen zeros positives) costs
  change ForestTableRun (forestTableCfg (some .outputFlags) first) (forestTableCfg none last)
    (flags.length+1+(paid.length+1)+(boot.length+1)) at all
  simpa only [first,last,show flags.length+1+(paid.length+1)+(boot.length+1) = boot.length+paid.length+flags.length+3 by omega]
    using all

private theorem forestTableCostSize (weight : Option ℕ) :
    (forestTableCostSuffix weight).length ≤ (forestTablePriceDigits weight).length+3 := by
  cases weight with
  | none => decide
  | some price =>
    cases price with
    | zero => decide
    | succ value =>
      simp only [forestTableCostSuffix,forestTablePriceDigits,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
      omega

private theorem forestTableKeySize (a b : ℕ) : (encodeSteinerUnaryArcRows [(a,b)]).length = a+b+2 := by
  rw [forestTableFields]
  simp only [forestTableField,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

private theorem forestTableSizeBounds (rows : List ((ℕ × ℕ) × Option ℕ)) :
    rows.length ≤ (forestTableValues rows).length ∧
    (rows.flatMap forestTableBootRow).length ≤ (forestTableRanks rows).length+(forestTableValues rows).length+rows.length ∧
    (rows.flatMap forestTablePaidRow).length ≤ (forestTableRanks rows).length := by
  induction rows with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | cons row rows ih =>
    obtain ⟨⟨a,b⟩,weight⟩ := row
    obtain ⟨count,boot,paid⟩ := ih
    have cost := forestTableCostSize weight
    have bootRow : (forestTableBootRow ((a,b),weight)).length ≤ a+b+2+(forestTablePriceDigits weight).length+3 := by
      simp only [forestTableBootRow,forestTableBootKey,List.length_append,List.length_map,forestTableKeySize]
      omega
    have paidRow : (forestTablePaidRow ((a,b),weight)).length ≤ a+b+2 := by
      unfold forestTablePaidRow
      split <;> simp [forestTableKeySize]
    rw [forestTableRanks_cons,forestTableValues_cons]
    simp only [List.length_cons,List.flatMap_cons,List.length_append,forestTableKeyUnary,List.length_replicate]
    exact ⟨by omega,by omega,by omega⟩

/-- The price, paid and zero fields together have linear output size. -/
theorem steinerUnaryForestPriceTableAnswer_length_le (rows : List ((ℕ × ℕ) × Option ℕ)) :
    (steinerUnaryForestPriceTableAnswer rows).length ≤ 3*(encodeSteinerUnaryForestPriceTable rows).length := by
  obtain ⟨count,boot,paid⟩ := forestTableSizeBounds rows
  simp only [steinerUnaryForestPriceTableAnswer,encodeSteinerUnaryForestPriceTable,forestTableFlags,
    List.length_cons,List.length_append,List.length_map]
  omega

/-- The transition bound includes the initial split, ordered scan and final assembly. -/
def steinerUnaryForestPriceTableTime (X : ℕ) : ℕ := 5*X+1

/-- Native price and free-field preparation on the ordered ranks and classified values. -/
def steinerUnaryForestPriceTableMachine_run (rows : List ((ℕ × ℕ) × Option ℕ)) :
    let input := encodeSteinerUnaryForestPriceTable rows
    TM2OutputsInTime steinerUnaryForestPriceTableMachine input (some (steinerUnaryForestPriceTableAnswer rows))
      (steinerUnaryForestPriceTableTime input.length) := by
  let ranks := forestTableRanks rows
  let values := forestTableValues rows
  let boot := rows.flatMap forestTableBootRow
  let paid := rows.flatMap forestTablePaidRow
  let zeros := forestTableFlags rows
  have allowed (symbol : ForestTableSymbol) (present : symbol ∈ ranks) : forestTableReadKeys.accept (some symbol) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have prepare := forestTablePrepare ranks values allowed
  have scan := forestTableRowsRun rows {}
  rw [List.append_nil,List.append_nil,List.append_nil] at scan
  have finish := forestTableOutputRun boot paid zeros
  have run := forestTableThen (forestTableThen prepare scan) finish
  change ForestTableRun (initList _ _) (haltList _ _) _
  rw [forestTableInit,forestTableHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  obtain ⟨count,bootSize,paidSize⟩ := forestTableSizeBounds rows
  change 2*ranks.length+2+(ranks.length+values.length+rows.length+1)+(boot.length+paid.length+zeros.length+3) ≤
    steinerUnaryForestPriceTableTime (encodeSteinerUnaryForestPriceTable rows).length
  simp only [steinerUnaryForestPriceTableTime,encodeSteinerUnaryForestPriceTable,List.length_append,List.length_cons,
    zeros,forestTableFlags,List.length_map,ranks,values,boot,paid]
  omega

/-- The complete price-table transformation has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestPriceTableMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestPriceTable id steinerUnaryForestPriceTableAnswer where
  tm := steinerUnaryForestPriceTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X+Polynomial.C 1
  outputsFun rows := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryForestPriceTableTime] using steinerUnaryForestPriceTableMachine_run rows

private def forestTableNatRows {N : ℕ} (rows : List ((Fin N × Fin N) × Option ℕ)) : List ((ℕ × ℕ) × Option ℕ) :=
  rows.map fun row => (steinerUnaryArcValues row.1,row.2)

/-- The weighted startup and paid-row words are followed by one intrinsic free flag per key. -/
def encodeSteinerUnaryForestWeightedFields {N : ℕ} (prices : List ((Fin N × Fin N) × Option ℕ))
    (paid : List (Fin N × Fin N)) (zeros : List Bool) : List ForestTableSymbol :=
  (encodeSteinerUnaryWeightedBoot prices).map forestTableWeighted++forestTableBoundary::
    ((encodeSteinerUnaryArcRows (paid.map steinerUnaryArcValues)).map forestTablePaidKey++
      forestTableBoundary::zeros.map forestTableFlag)

private theorem forestTableBootRow_indexed {N : ℕ} (key : Fin N × Fin N) (weight : Option ℕ) :
    (encodeSteinerUnaryWeightedBoot [(key,positiveForestPrice weight)]).map forestTableWeighted =
      forestTableBootRow (steinerUnaryArcValues key,weight) := by
  simp only [encodeSteinerUnaryWeightedBoot,encodeSteinerUnaryWeightedPrices,encodeSteinerUnaryWeightedInitialCosts,
    List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  let ranks := encodeSteinerUnaryArcRows [steinerUnaryArcValues key]
  change ((ranks.map (Sum.inl : Option Bool → SteinerAlignmentSymbol) ++
    (match (positiveForestPrice weight).map (fun value => List.replicate value true) with
      | none => [.inr (false,true),.inr (true,true)]
      | some bits => .inr (true,false)::(encodeSteinerAlignmentWord bits++[.inl none,.inr (true,true)]))).map
      (fun symbol => (Sum.inr (Sum.inl symbol) : SteinerWeightedBootSymbol))).map forestTableWeighted =
    ranks.map (fun symbol => forestTableBoot (.inl symbol))++forestTableCostSuffix weight
  simp only [List.map_append,List.map_map]
  apply congrArg (List.append (ranks.map (fun symbol => forestTableBoot (.inl symbol))))
  cases weight with
  | none => rfl
  | some price =>
    cases price with
    | zero => rfl
    | succ cost =>
      simp [positiveForestPrice,Option.filter,forestTableCostSuffix,encodeSteinerAlignmentWord,forestTableBoot,
        List.map_replicate,List.map_append,Function.comp_def]

private theorem forestTableBootRows_indexed {N : ℕ} (rows : List ((Fin N × Fin N) × Option ℕ)) :
    ((forestTableNatRows rows).flatMap forestTableBootRow) =
      (encodeSteinerUnaryWeightedBoot (steinerForestPositivePriceRows rows)).map forestTableWeighted := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨key,weight⟩ := row
    have append : (encodeSteinerUnaryWeightedBoot ((key,positiveForestPrice weight)::steinerForestPositivePriceRows rows)).map
        forestTableWeighted = (encodeSteinerUnaryWeightedBoot [(key,positiveForestPrice weight)]).map forestTableWeighted++
          (encodeSteinerUnaryWeightedBoot (steinerForestPositivePriceRows rows)).map forestTableWeighted := by
      simp only [encodeSteinerUnaryWeightedBoot,encodeSteinerUnaryWeightedPrices,encodeSteinerUnaryWeightedInitialCosts,
        List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append]
    rw [forestTableBootRow_indexed] at append
    change forestTableBootRow (steinerUnaryArcValues key,weight)++(forestTableNatRows rows).flatMap forestTableBootRow = _
    rw [ih]
    exact append.symm

private theorem forestTablePaidRows_indexed {N : ℕ} (rows : List ((Fin N × Fin N) × Option ℕ)) :
    ((forestTableNatRows rows).flatMap forestTablePaidRow) =
      (encodeSteinerUnaryArcRows ((steinerForestPositivePriceKeys rows).map steinerUnaryArcValues)).map forestTablePaidKey := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨key,weight⟩ := row
    change forestTablePaidRow (steinerUnaryArcValues key,weight)++(forestTableNatRows rows).flatMap forestTablePaidRow = _
    rw [ih]
    cases weight with
    | none => rfl
    | some price =>
      cases price with
      | zero => rfl
      | succ cost =>
        have keep : (positiveForestPrice (some (cost+1))).isSome = true := by simp [positiveForestPrice,Option.filter]
        change (encodeSteinerUnaryArcRows [steinerUnaryArcValues key]).map forestTablePaidKey++
            (encodeSteinerUnaryArcRows ((steinerForestPositivePriceKeys rows).map steinerUnaryArcValues)).map forestTablePaidKey = _
        simp only [steinerForestPositivePriceKeys,List.filter_cons,keep,ite_true,List.map_cons]
        rw [← List.map_append,← encodeSteinerUnaryArcRows_append]
        rfl

/-- The native outputs use precisely the weighted solver's boot and paid-row encodings. -/
theorem steinerUnaryForestPriceTableAnswer_indexed {N : ℕ} (rows : List ((Fin N × Fin N) × Option ℕ)) :
    steinerUnaryForestPriceTableAnswer (forestTableNatRows rows) =
      encodeSteinerUnaryForestWeightedFields (steinerForestPositivePriceRows rows)
        (steinerForestPositivePriceKeys rows) (steinerForestZeroPriceFlags rows) := by
  unfold steinerUnaryForestPriceTableAnswer encodeSteinerUnaryForestWeightedFields
  rw [forestTableBootRows_indexed,forestTablePaidRows_indexed]
  simp only [forestTableFlags,forestTableNatRows,steinerForestZeroPriceFlags,List.map_map]
  rfl

/-- Canonical rank keys and their classified copied prices in the input pair order. -/
noncomputable def steinerUnaryForestPriceTableGraphRows {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :
    List ((ℕ × ℕ) × Option ℕ) :=
  forestTableNatRows (steinerForestOrderedCopiedWeights G height)

/-- The two supplied streams agree exactly with native pair enumeration and copied price output. -/
theorem encodeSteinerUnaryForestPriceTableGraphRows_eq {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    encodeSteinerUnaryForestPriceTable (steinerUnaryForestPriceTableGraphRows graph.toFinset height) =
      (steinerUnaryForestPairEnumerationAnswer height n).map forestTableRank++forestTableBoundary::
        (steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)).map forestTableInput := by
  rw [steinerUnaryForestWeightsAnswer_eq]
  unfold encodeSteinerUnaryForestPriceTable forestTableRanks forestTableValues steinerUnaryForestPriceTableGraphRows
  simp only [forestTableNatRows,steinerForestOrderedCopiedWeights,List.map_map]
  rfl

/-- The native table preparation emits the existing weighted fields and exact intrinsic free flags. -/
noncomputable def steinerUnaryForestPriceTableMachine_run_graph {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (requests : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestPriceTable (steinerUnaryForestPriceTableGraphRows G height)
    let prepared := steinerUnaryWeightedForestInput G height requests
    let zeros := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height)
    TM2OutputsInTime steinerUnaryForestPriceTableMachine raw
      (some (encodeSteinerUnaryForestWeightedFields prepared.prices prepared.paid zeros))
      (steinerUnaryForestPriceTableTime raw.length) := by
  have run := steinerUnaryForestPriceTableMachine_run (steinerUnaryForestPriceTableGraphRows G height)
  change TM2OutputsInTime steinerUnaryForestPriceTableMachine _ (some (steinerUnaryForestPriceTableAnswer
    (forestTableNatRows (steinerForestOrderedCopiedWeights G height)))) _ at run
  rw [steinerUnaryForestPriceTableAnswer_indexed,steinerForestOrderedCopiedWeights_prices G height requests,
    steinerForestOrderedCopiedWeights_paid G height requests] at run
  exact run

end OnlineReachabilityPreservers
