import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryBitWordLookupMachine
import OnlineReachabilityPreservers.SteinerUnaryResidualGraphMachine

/-! Extract the ordered capacity cells from a signed flow table without altering their binary words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SignedCellsSymbol := SteinerGraphSeedStartSymbol
private def signedCellsWire := steinerGraphSeedWordSymbol
private def signedCellsDelimiter : SignedCellsSymbol := signedCellsWire none
private def signedCellsTestEnd : SignedCellsSymbol := Sum.inl ()
private def signedCellsDigits (bits : List Bool) : List SignedCellsSymbol :=
  bits.map (signedCellsWire ∘ some)
private def signedCellsCount (count : ℕ) : List SignedCellsSymbol :=
  List.replicate count (signedCellsWire (some true))++[signedCellsDelimiter]

/-- Keep the unary vertex count followed by one delimited low-first capacity per input row. -/
def steinerUnarySignedCapacityCellsAnswer {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    List SteinerGraphSeedStartSymbol :=
  signedCellsCount n++(encodeSteinerUnaryBitCells (rows.map BinaryCapacityFlowRow.capacity)).map steinerGraphSeedWordSymbol

/-- The input vertex count precedes the exact dense table word used by native lookup. -/
theorem steinerUnarySignedCapacityCellsAnswer_parts {n : ℕ}
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    steinerUnarySignedCapacityCellsAnswer rows =
      (List.replicate n (some true)++none::encodeSteinerUnaryBitCells (rows.map BinaryCapacityFlowRow.capacity)).map
        steinerGraphSeedWordSymbol := by
  simp only [steinerUnarySignedCapacityCellsAnswer,signedCellsCount,signedCellsWire,signedCellsDelimiter,
    List.map_append,List.map_replicate,List.map_cons,List.append_assoc,List.singleton_append]

private theorem signedCellsAnswer_cons {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    (encodeSteinerUnaryBitCells ((row::rows).map BinaryCapacityFlowRow.capacity)).map signedCellsWire =
      (signedCellsDigits row.capacity++[signedCellsDelimiter])++
        (encodeSteinerUnaryBitCells (rows.map BinaryCapacityFlowRow.capacity)).map signedCellsWire := by
  simp only [List.map_cons,encodeSteinerUnaryBitCells,List.flatMap_cons,List.map_append,List.map_map,
    signedCellsDigits,signedCellsDelimiter,List.map_nil]

private def signedCellsRowWord {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) : List SignedCellsSymbol :=
  (encodeSteinerBinaryResidualTest row.flow row.capacity).map signedCellsWire++
    signedCellsTestEnd::(signedCellsCount row.arc.1.val++signedCellsCount row.arc.2.val)

private theorem signedCellsInput {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    encodeSteinerUnaryResidualGraph rows = signedCellsCount n++rows.flatMap signedCellsRowWord := by
  rfl

private theorem signedCellsRowWord_shape {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) :
    signedCellsRowWord row =
      signedCellsWire (some row.flow.negative)::(signedCellsDigits row.flow.magnitude++signedCellsDelimiter::
        (signedCellsDigits row.capacity++signedCellsTestEnd::
          (signedCellsDigits (List.replicate row.arc.1.val true)++signedCellsDelimiter::
            (signedCellsDigits (List.replicate row.arc.2.val true)++[signedCellsDelimiter])))) := by
  simp only [signedCellsRowWord,encodeSteinerBinaryResidualTest,encodeSteinerBinaryComparison,signedCellsDigits,
    signedCellsDelimiter,signedCellsCount,List.map_cons,List.map_append,List.map_map,List.map_replicate,
    Function.comp_apply,List.cons_append,List.append_assoc,List.nil_append]

private inductive SignedCellsField where
  | header | flow | capacity | source | target
  deriving DecidableEq

private instance : Fintype SignedCellsField where
  elems := {.header,.flow,.capacity,.source,.target}
  complete := by intro part; cases part <;> simp

private inductive SignedCellsLabel where
  | scan (part : SignedCellsField) | row | restore
  deriving Fintype

private abbrev SignedCellsRegister := Option SignedCellsSymbol
private abbrev SignedCellsCode := StackMachineTag.Program (Fin 2) SignedCellsSymbol SignedCellsLabel SignedCellsRegister

private def signedCellsNext (label : SignedCellsLabel) : SignedCellsCode := load (fun _ => none) (goto fun _ => label)

private def signedCellsKeep : SignedCellsField → Bool
  | .header | .capacity => true
  | _ => false

private def signedCellsEnd : SignedCellsField → SignedCellsSymbol
  | .capacity => signedCellsTestEnd
  | _ => signedCellsDelimiter

private def signedCellsAfter : SignedCellsField → SignedCellsLabel
  | .header | .target => .row
  | .flow => .scan .capacity
  | .capacity => .scan .source
  | .source => .scan .target

private def signedCellsRestore : StackPrefixMove (Fin 2) SignedCellsSymbol SignedCellsLabel SignedCellsRegister where
  source := 1
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def signedCellsProgram : SignedCellsLabel → SignedCellsCode
  | .scan part => pop 0 (fun _ seen => seen) <|
      branch (fun seen => decide (seen = some (signedCellsEnd part)))
        (if signedCellsKeep part then push 1 (fun _ => signedCellsDelimiter) (signedCellsNext (signedCellsAfter part))
         else signedCellsNext (signedCellsAfter part))
        (if signedCellsKeep part then push 1 (fun seen => seen.getD signedCellsDelimiter) (signedCellsNext (.scan part))
         else signedCellsNext (.scan part))
  | .row => pop 0 (fun _ seen => seen) <|
      branch Option.isSome (signedCellsNext (.scan .flow)) (signedCellsNext .restore)
  | .restore => signedCellsRestore.code

/-- Scan the signed row fields once, keeping the count and capacities, then restore their order. -/
abbrev steinerUnarySignedCapacityCellsMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := SignedCellsSymbol
  Λ := SignedCellsLabel
  σ := SignedCellsRegister
  m := signedCellsProgram
  main := .scan .header
  initialState := none

private def signedCellsTapes (input held : List SignedCellsSymbol) : Fin 2 → List SignedCellsSymbol := ![input,held]

private def signedCellsCfg (label : Option SignedCellsLabel) (input held : List SignedCellsSymbol) :
    steinerUnarySignedCapacityCellsMachine.Cfg := ⟨label,none,signedCellsTapes input held⟩

private abbrev SignedCellsRun (a b : steinerUnarySignedCapacityCellsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnarySignedCapacityCellsMachine.step a (some b) clock

private def signedCellsOne {a b : steinerUnarySignedCapacityCellsMachine.Cfg}
    (transition : steinerUnarySignedCapacityCellsMachine.step a = some b) : SignedCellsRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def signedCellsThen {a b c : steinerUnarySignedCapacityCellsMachine.Cfg} {first second : ℕ}
    (left : SignedCellsRun a b first) (right : SignedCellsRun b c second) : SignedCellsRun a c (first+second) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private theorem signedCellsUpdateInput (input held word : List SignedCellsSymbol) :
    Function.update (signedCellsTapes input held) 0 word = signedCellsTapes word held := by
  funext slot
  fin_cases slot <;> simp [signedCellsTapes,Function.update]

private theorem signedCellsUpdateHeld (input held word : List SignedCellsSymbol) :
    Function.update (signedCellsTapes input held) 1 word = signedCellsTapes input word := by
  funext slot
  fin_cases slot <;> simp [signedCellsTapes,Function.update]

private def signedCellsEmitted (part : SignedCellsField) (word : List SignedCellsSymbol) : List SignedCellsSymbol :=
  if signedCellsKeep part then word else []

private def signedCellsFieldStep (part : SignedCellsField) (bit : Bool) (input held : List SignedCellsSymbol) :
    SignedCellsRun (signedCellsCfg (some (.scan part)) (signedCellsWire (some bit)::input) held)
      (signedCellsCfg (some (.scan part)) input (signedCellsEmitted part [signedCellsWire (some bit)]++held)) 1 := by
  apply signedCellsOne
  change some (TM2.stepAux (signedCellsProgram (.scan part)) none
    (signedCellsTapes (signedCellsWire (some bit)::input) held)) = _
  have head : signedCellsTapes (signedCellsWire (some bit)::input) held 0 = signedCellsWire (some bit)::input := rfl
  have keep : signedCellsTapes input held 1 = held := rfl
  cases part <;> cases bit <;> unfold signedCellsProgram
  all_goals rw [TM2.stepAux,head,List.head?_cons,List.tail_cons,signedCellsUpdateInput]
  all_goals first
    | change some (TM2.Cfg.mk _ _ (Function.update (signedCellsTapes input held) 1 _)) = _
      rw [keep,signedCellsUpdateHeld]
      rfl
    | rfl

private def signedCellsFieldLast (part : SignedCellsField) (input held : List SignedCellsSymbol) :
    SignedCellsRun (signedCellsCfg (some (.scan part)) (signedCellsEnd part::input) held)
      (signedCellsCfg (some (signedCellsAfter part)) input (signedCellsEmitted part [signedCellsDelimiter]++held)) 1 := by
  apply signedCellsOne
  change some (TM2.stepAux (signedCellsProgram (.scan part)) none
    (signedCellsTapes (signedCellsEnd part::input) held)) = _
  have head : signedCellsTapes (signedCellsEnd part::input) held 0 = signedCellsEnd part::input := rfl
  have keep : signedCellsTapes input held 1 = held := rfl
  cases part <;> unfold signedCellsProgram
  all_goals rw [TM2.stepAux,head,List.head?_cons,List.tail_cons,signedCellsUpdateInput]
  all_goals first
    | change some (TM2.Cfg.mk _ _ (Function.update (signedCellsTapes input held) 1 _)) = _
      rw [keep,signedCellsUpdateHeld]
      rfl
    | rfl

private def signedCellsFieldRun (part : SignedCellsField) (bits : List Bool) (input held : List SignedCellsSymbol) :
    SignedCellsRun
      (signedCellsCfg (some (.scan part)) (signedCellsDigits bits++signedCellsEnd part::input) held)
      (signedCellsCfg (some (signedCellsAfter part)) input
        ((signedCellsEmitted part (signedCellsDigits bits++[signedCellsDelimiter])).reverse++held))
      (bits.length+1) := by
  induction bits generalizing held with
  | nil =>
    simp only [signedCellsDigits,List.map_nil,List.nil_append,List.length_nil,Nat.zero_add]
    cases part <;> exact signedCellsFieldLast _ input held
  | cons bit bits ih =>
    let live := signedCellsDigits bits++signedCellsEnd part::input
    have first := signedCellsFieldStep part bit live held
    have rest := ih (signedCellsEmitted part [signedCellsWire (some bit)]++held)
    have combined := signedCellsThen first rest
    have word : (signedCellsEmitted part (signedCellsDigits bits++[signedCellsDelimiter])).reverse++
        (signedCellsEmitted part [signedCellsWire (some bit)]++held) =
        (signedCellsEmitted part (signedCellsDigits (bit::bits)++[signedCellsDelimiter])).reverse++held := by
      cases part <;> simp [signedCellsEmitted,signedCellsKeep,signedCellsDigits,List.reverse_append,List.append_assoc]
    rw [word] at combined
    simpa only [signedCellsDigits,List.map_cons,List.cons_append,List.length_cons,Nat.add_left_comm,
      Nat.add_comm,Nat.add_assoc,Function.comp_apply,live] using combined

private def signedCellsSign (sign : Bool) (input held : List SignedCellsSymbol) :
    SignedCellsRun (signedCellsCfg (some .row) (signedCellsWire (some sign)::input) held)
      (signedCellsCfg (some (.scan .flow)) input held) 1 := by
  apply signedCellsOne
  change some (TM2.stepAux (signedCellsProgram .row) none
    (signedCellsTapes (signedCellsWire (some sign)::input) held)) = _
  have head : signedCellsTapes (signedCellsWire (some sign)::input) held 0 = signedCellsWire (some sign)::input := rfl
  rw [signedCellsProgram,TM2.stepAux,head,List.head?_cons,List.tail_cons,signedCellsUpdateInput]
  rfl

private def signedCellsEndRows (held : List SignedCellsSymbol) :
    SignedCellsRun (signedCellsCfg (some .row) [] held) (signedCellsCfg (some .restore) [] held) 1 := by
  apply signedCellsOne
  change some (TM2.stepAux (signedCellsProgram .row) none (signedCellsTapes [] held)) = _
  have head : signedCellsTapes [] held 0 = [] := rfl
  rw [signedCellsProgram,TM2.stepAux,head,signedCellsUpdateInput]
  rfl

private def signedCellsRowRun {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) (input held : List SignedCellsSymbol) :
    SignedCellsRun (signedCellsCfg (some .row) (signedCellsRowWord row++input) held)
      (signedCellsCfg (some .row) input
        ((signedCellsDigits row.capacity++[signedCellsDelimiter]).reverse++held)) (signedCellsRowWord row).length := by
  let target := signedCellsDigits (List.replicate row.arc.2.val true)++signedCellsDelimiter::input
  let source := signedCellsDigits (List.replicate row.arc.1.val true)++signedCellsDelimiter::target
  let capacity := signedCellsDigits row.capacity++signedCellsTestEnd::source
  let flow := signedCellsDigits row.flow.magnitude++signedCellsDelimiter::capacity
  let kept := (signedCellsDigits row.capacity++[signedCellsDelimiter]).reverse++held
  have first := signedCellsSign row.flow.negative flow held
  have second := signedCellsFieldRun .flow row.flow.magnitude capacity held
  have third := signedCellsFieldRun .capacity row.capacity source held
  have fourth := signedCellsFieldRun .source (List.replicate row.arc.1.val true) target kept
  have fifth := signedCellsFieldRun .target (List.replicate row.arc.2.val true) input kept
  change SignedCellsRun _ (signedCellsCfg (some (.scan .capacity)) capacity held) _ at second
  change SignedCellsRun _ (signedCellsCfg (some (.scan .source)) source kept) _ at third
  change SignedCellsRun _ (signedCellsCfg (some (.scan .target)) target kept) _ at fourth
  change SignedCellsRun _ (signedCellsCfg (some .row) input kept) _ at fifth
  have run := signedCellsThen (signedCellsThen (signedCellsThen (signedCellsThen first second) third) fourth) fifth
  rw [signedCellsRowWord_shape]
  simp only [List.cons_append,List.append_assoc,List.length_cons,List.length_append,List.length_nil,
    signedCellsDigits,List.length_map,List.length_replicate] at run ⊢
  simpa only [flow,capacity,source,target,kept,signedCellsDigits,List.append_assoc,List.cons_append,List.nil_append,
    Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run

private def signedCellsRowsRun {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (held : List SignedCellsSymbol) :
    SignedCellsRun (signedCellsCfg (some .row) (rows.flatMap signedCellsRowWord) held)
      (signedCellsCfg (some .restore) [] (((encodeSteinerUnaryBitCells
        (rows.map BinaryCapacityFlowRow.capacity)).map signedCellsWire).reverse++held))
      ((rows.flatMap signedCellsRowWord).length+1) := by
  induction rows generalizing held with
  | nil => exact signedCellsEndRows held
  | cons row rows ih =>
    have first := signedCellsRowRun row (rows.flatMap signedCellsRowWord) held
    have rest := ih ((signedCellsDigits row.capacity++[signedCellsDelimiter]).reverse++held)
    have run := signedCellsThen first rest
    simpa only [List.flatMap_cons,List.length_append,Nat.add_assoc,signedCellsAnswer_cons,List.reverse_append,
      List.append_assoc] using run

private def signedCellsFinish (answer : List SignedCellsSymbol) :
    SignedCellsRun (signedCellsCfg (some .restore) [] answer.reverse)
      (signedCellsCfg none answer []) (answer.length+1) := by
  let before := signedCellsTapes [] answer.reverse
  let after := signedCellsTapes answer []
  have shape : signedCellsRestore.afterTapes answer.reverse [] before = after := by
    change Function.update (Function.update before (0 : Fin 2) ([]++answer.reverse.reverse++before 0)) 1 [] = _
    have empty : before 0 = [] := rfl
    rw [empty,List.reverse_reverse,List.nil_append,List.append_nil]
    exact (congrArg (fun words => Function.update words (1 : Fin 2) [])
      (signedCellsUpdateInput [] answer.reverse answer)).trans (signedCellsUpdateHeld answer answer.reverse [])
  have run := signedCellsRestore.runAll (host := signedCellsProgram) rfl answer.reverse before rfl rfl
  rw [shape,List.length_reverse] at run
  exact run

/-- Each discarded field saves symbols and each capacity terminator is replaced by one delimiter. -/
theorem steinerUnarySignedCapacityCellsAnswer_length_le {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    (steinerUnarySignedCapacityCellsAnswer rows).length ≤ (encodeSteinerUnaryResidualGraph rows).length := by
  have contained : ((encodeSteinerUnaryBitCells (rows.map BinaryCapacityFlowRow.capacity)).map signedCellsWire).length ≤
      (rows.flatMap signedCellsRowWord).length := by
    induction rows with
    | nil => exact le_rfl
    | cons row rows ih =>
      simp only [signedCellsAnswer_cons,List.flatMap_cons,List.length_append]
      apply Nat.add_le_add _ ih
      rw [signedCellsRowWord_shape]
      simp only [List.length_cons,List.length_append,List.length_nil]
      omega
  rw [signedCellsInput,steinerUnarySignedCapacityCellsAnswer,List.length_append,List.length_append]
  exact Nat.add_le_add_left contained _

/-- The table of capacity cells is emitted in at most two linear passes over the supplied word. -/
noncomputable def steinerUnarySignedCapacityCellsMachine_run {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    let raw := encodeSteinerUnaryResidualGraph rows
    TM2OutputsInTime steinerUnarySignedCapacityCellsMachine raw (some (steinerUnarySignedCapacityCellsAnswer rows))
      (2*raw.length+2) := by
  let fields := rows.flatMap signedCellsRowWord
  let answer := steinerUnarySignedCapacityCellsAnswer rows
  have count := signedCellsFieldRun .header (List.replicate n true) fields []
  have cells := signedCellsRowsRun rows (signedCellsCount n).reverse
  have begin : (signedCellsDigits (List.replicate n true)++signedCellsEnd .header::fields) =
      encodeSteinerUnaryResidualGraph rows := by
    rw [signedCellsInput,signedCellsCount,List.append_assoc]
    simp only [signedCellsDigits,List.map_replicate,Function.comp_apply,signedCellsEnd,List.singleton_append,fields]
  have held : ((encodeSteinerUnaryBitCells (rows.map BinaryCapacityFlowRow.capacity)).map signedCellsWire).reverse++
      (signedCellsCount n).reverse = answer.reverse := by
    simp only [answer,steinerUnarySignedCapacityCellsAnswer,List.reverse_append,signedCellsWire]
  rw [begin] at count
  rw [held] at cells
  have counted : SignedCellsRun (signedCellsCfg (some (.scan .header)) (encodeSteinerUnaryResidualGraph rows) [])
      (signedCellsCfg (some .row) fields (signedCellsCount n).reverse) (n+1) := by
    simpa [signedCellsDigits,signedCellsCount,signedCellsAfter,signedCellsEmitted,signedCellsKeep] using count
  have h := signedCellsThen (signedCellsThen counted cells) (signedCellsFinish answer)
  have initial : initList steinerUnarySignedCapacityCellsMachine (encodeSteinerUnaryResidualGraph rows) =
      signedCellsCfg (some (.scan .header)) (encodeSteinerUnaryResidualGraph rows) [] := by
    apply congrArg (TM2.Cfg.mk (some (SignedCellsLabel.scan .header)) none)
    funext slot
    fin_cases slot <;> rfl
  have final : haltList steinerUnarySignedCapacityCellsMachine answer = signedCellsCfg none answer [] := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnarySignedCapacityCellsMachine (encodeSteinerUnaryResidualGraph rows))
    (some (haltList steinerUnarySignedCapacityCellsMachine answer)) _
  rw [initial,final]
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  have answerSize : answer.length ≤ (encodeSteinerUnaryResidualGraph rows).length :=
    steinerUnarySignedCapacityCellsAnswer_length_le rows
  have length : (encodeSteinerUnaryResidualGraph rows).length = n+1+fields.length := by
    rw [signedCellsInput]
    simp only [signedCellsCount,List.length_append,List.length_replicate,List.length_cons,List.length_nil,fields]
  change n+1+(fields.length+1)+(answer.length+1) ≤ 2*(encodeSteinerUnaryResidualGraph rows).length+2
  rw [length] at answerSize ⊢
  omega

/-- The capacity-cell adapter is linear on all well-framed signed tables. -/
noncomputable def steinerUnarySignedCapacityCellsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (BinaryCapacityFlowRow (Fin n × Fin n)) => encodeSteinerUnaryResidualGraph input.2)
      id (fun input => steinerUnarySignedCapacityCellsAnswer input.2) where
  tm := steinerUnarySignedCapacityCellsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnarySignedCapacityCellsMachine_run input.2

end OnlineReachabilityPreservers
