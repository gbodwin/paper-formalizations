import OnlineReachabilityPreservers.SteinerUnaryForestPriceFramesMachine

/-! Evaluate the native classified price at every canonical forest pair in order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriceRowsSymbol := SteinerForestPriceFramesSymbol
private def priceRowsBoundary : PriceRowsSymbol := .inl ()
private def priceRowsFrame (word : List SteinerForestArcPriceSymbol) : List PriceRowsSymbol :=
  word.map Sum.inr++[priceRowsBoundary]

/-- The stream consists of the same individually delimited packets emitted by native price framing. -/
def encodeSteinerUnaryForestPriceRows (rows : List SteinerForestDecodedPriceInput) : List PriceRowsSymbol :=
  rows.flatMap fun row => priceRowsFrame (encodeSteinerUnaryForestRankPrice row)

/-- Emit the exact classified price word in every position, with the packet boundary retained. -/
noncomputable def steinerUnaryForestPriceRowsAnswer (rows : List SteinerForestDecodedPriceInput) : List PriceRowsSymbol :=
  rows.flatMap fun row => priceRowsFrame (steinerUnaryForestDecodedPriceAnswer row)

private abbrev PriceRowsChild := steinerUnaryForestRankPriceMachine
private instance : Fintype PriceRowsChild.Λ := PriceRowsChild.ΛFin
private instance : Fintype PriceRowsChild.σ := PriceRowsChild.σFin

private inductive PriceRowsLabel where
  | next | read | restore | price (state : PriceRowsChild.Λ) | collect | output
  deriving Fintype

private abbrev PriceRowsRegister := Option PriceRowsSymbol × PriceRowsChild.σ
private abbrev PriceRowsTapes := Fin 35 → List PriceRowsSymbol
private abbrev PriceRowsCode := StackMachineTag.Program (Fin 35) PriceRowsSymbol PriceRowsLabel PriceRowsRegister

private def priceRowsInitial : PriceRowsRegister := (none,PriceRowsChild.initialState)
private def priceRowsSlots : Fin 31 ↪ Fin 35 := Fin.castLEEmb (by decide)

private def priceRowsTag :
    StackMachineTag SteinerForestArcPriceSymbol PriceRowsSymbol PriceRowsChild.Λ PriceRowsLabel PriceRowsChild.σ PriceRowsRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .price
  writeRegister register := (none,register)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priceRowsMove (source destination : Fin 35) (apart : source ≠ destination)
    (delimiter : Option PriceRowsSymbol) (insert : List PriceRowsSymbol)
    (again : PriceRowsLabel) (after : Option PriceRowsLabel) :
    StackPrefixMove (Fin 35) PriceRowsSymbol PriceRowsLabel PriceRowsRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := priceRowsInitial
  record := fun seen => (seen,PriceRowsChild.initialState)
  read := Prod.fst
  read_record _ := rfl

private def priceRowsRead := priceRowsMove 31 32 (by decide) (some priceRowsBoundary) [] .read (some .restore)
private def priceRowsRestore := priceRowsMove 32 29 (by decide) none [] .restore (some (.price PriceRowsChild.main))
private def priceRowsCollect := priceRowsMove 22 33 (by decide) none [priceRowsBoundary] .collect (some .next)
private def priceRowsOutput := priceRowsMove 33 34 (by decide) none [] .output none

private def priceRowsGoto (state : PriceRowsLabel) : PriceRowsCode :=
  load (fun _ => priceRowsInitial) (goto fun _ => state)

private def priceRowsProgram : PriceRowsLabel → PriceRowsCode
  | .next => peek 31 (fun _ seen => (seen,PriceRowsChild.initialState)) <|
    branch (fun r => r.1.isSome) (priceRowsGoto .read) (priceRowsGoto .output)
  | .read => priceRowsRead.code
  | .restore => priceRowsRestore.code
  | .price state => StackIndexEmbedding.statement priceRowsSlots
    (priceRowsTag.returningStatement .collect (PriceRowsChild.m state))
  | .collect => priceRowsCollect.code
  | .output => priceRowsOutput.code

/-- The ranked price child reads and returns one packet while the stream remains on passive tapes. -/
abbrev steinerUnaryForestPriceRowsMachine : FinTM2 where
  K := Fin 35
  k₀ := 31
  k₁ := 34
  Γ _ := PriceRowsSymbol
  Λ := PriceRowsLabel
  σ := PriceRowsRegister
  m := priceRowsProgram
  main := .next
  initialState := priceRowsInitial

private def priceRowsPassive (raw saved : List PriceRowsSymbol) : PriceRowsTapes :=
  Function.update (Function.update (fun _ => []) 31 raw) 33 saved

private def priceRowsTapes (raw saved : List PriceRowsSymbol) (slot : Fin 35) (word : List PriceRowsSymbol) : PriceRowsTapes :=
  Function.update (priceRowsPassive raw saved) slot word

private def priceRowsCfg (state : Option PriceRowsLabel) (raw saved : List PriceRowsSymbol)
    (slot : Fin 35) (word : List PriceRowsSymbol) : steinerUnaryForestPriceRowsMachine.Cfg :=
  ⟨state,priceRowsInitial,priceRowsTapes raw saved slot word⟩

private abbrev PriceRowsRun (first last : steinerUnaryForestPriceRowsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestPriceRowsMachine.step first (some last) clock

private def priceRowsOne {first last : steinerUnaryForestPriceRowsMachine.Cfg}
    (step : steinerUnaryForestPriceRowsMachine.step first = some last) : PriceRowsRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def priceRowsThen {a b c : steinerUnaryForestPriceRowsMachine.Cfg} {x y : ℕ}
    (first : PriceRowsRun a b x) (next : PriceRowsRun b c y) : PriceRowsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem priceRowsInit (word : List PriceRowsSymbol) :
    initList steinerUnaryForestPriceRowsMachine word = priceRowsCfg (some .next) word [] 32 [] := by
  apply congrArg (fun tapes : PriceRowsTapes =>
    (⟨some .next,priceRowsInitial,tapes⟩ : steinerUnaryForestPriceRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem priceRowsHalt (word : List PriceRowsSymbol) :
    haltList steinerUnaryForestPriceRowsMachine word = priceRowsCfg none [] [] 34 word := by
  apply congrArg (fun tapes : PriceRowsTapes => (⟨none,priceRowsInitial,tapes⟩ : steinerUnaryForestPriceRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def priceRowsPrepare (input : List SteinerForestArcPriceSymbol) (rest saved : List PriceRowsSymbol) :
    PriceRowsRun (priceRowsCfg (some .next) (priceRowsFrame input++rest) saved 32 [])
      (priceRowsCfg (some (.price PriceRowsChild.main)) rest saved 29 (input.map Sum.inr)) (2*input.length+3) := by
  let W := input.map (Sum.inr : SteinerForestArcPriceSymbol → PriceRowsSymbol)
  let raw := priceRowsFrame input++rest
  let initial := priceRowsTapes raw saved 32 []
  let middle := priceRowsTapes rest saved 32 W.reverse
  have go : PriceRowsRun (priceRowsCfg (some .next) raw saved 32 []) (priceRowsCfg (some .read) raw saved 32 []) 1 := by
    apply priceRowsOne
    cases input <;> rfl
  have before : initial 31 = W++priceRowsBoundary::rest := by
    simp [initial,priceRowsTapes,priceRowsPassive,raw,priceRowsFrame,W,List.append_assoc]
  have allowed (symbol : PriceRowsSymbol) (present : symbol ∈ W) : priceRowsRead.accept (some symbol) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have read := priceRowsRead.run (host := priceRowsProgram) rfl W (priceRowsBoundary::rest) initial before allowed rfl
  have moved : priceRowsRead.afterTapes W (priceRowsBoundary::rest) initial = middle := by
    simp only [StackPrefixMove.afterTapes,priceRowsRead,priceRowsMove,List.nil_append,List.tail_cons,initial,middle,
      priceRowsTapes,priceRowsPassive,Function.update_self,Function.update_idem,List.append_nil]
    funext slot
    by_cases rawSlot : slot = 31 <;> by_cases scratchSlot : slot = 32 <;> simp [Function.update_apply,rawSlot,scratchSlot]
  rw [moved] at read
  have restore := priceRowsRestore.runAll (host := priceRowsProgram) rfl W.reverse middle rfl rfl
  have restored : priceRowsRestore.afterTapes W.reverse [] middle = priceRowsTapes rest saved 29 W := by
    simp only [StackPrefixMove.afterTapes,priceRowsRestore,priceRowsMove,List.nil_append,List.reverse_reverse,
      List.tail_nil,middle,priceRowsTapes,priceRowsPassive]
    funext slot
    by_cases scratchSlot : slot = 32
    · subst slot
      rfl
    by_cases childSlot : slot = 29
    · subst slot
      simp
    simp [scratchSlot,childSlot]
  rw [restored] at restore
  have both := priceRowsThen (priceRowsThen go read) restore
  change PriceRowsRun (priceRowsCfg (some .next) raw saved 32 []) (priceRowsCfg
    (some (.price PriceRowsChild.main)) rest saved 29 W) (1+(W.length+1)+(W.reverse.length+1)) at both
  simpa only [List.length_reverse,W,List.length_map,show 1+(input.length+1)+(input.length+1) = 2*input.length+3 by omega]
    using both

private theorem priceRowsVacant (raw saved : List PriceRowsSymbol) (slot : Fin 31) :
    priceRowsPassive raw saved (priceRowsSlots slot) = [] := by
  have rawSlot : priceRowsSlots slot ≠ 31 := by
    intro same
    have value := congrArg Fin.val same
    change slot.val = 31 at value
    omega
  have savedSlot : priceRowsSlots slot ≠ 33 := by
    intro same
    have value := congrArg Fin.val same
    change slot.val = 33 at value
    omega
  simp [priceRowsPassive,rawSlot,savedSlot]

private noncomputable def priceRowsEvaluate (input : SteinerForestDecodedPriceInput) (raw saved : List PriceRowsSymbol) :
    let word := encodeSteinerUnaryForestRankPrice input
    let result := steinerUnaryForestDecodedPriceAnswer input
    PriceRowsRun (priceRowsCfg (some (.price PriceRowsChild.main)) raw saved 29 (word.map Sum.inr))
      (priceRowsCfg (some .collect) raw saved 22 (result.map Sum.inr))
      (steinerUnaryForestRankPriceTime input.height word.length) := by
  let word := encodeSteinerUnaryForestRankPrice input
  let result := steinerUnaryForestDecodedPriceAnswer input
  let passive := priceRowsPassive raw saved
  have vacant := priceRowsVacant raw saved
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton priceRowsSlots priceRowsTag .collect passive
    vacant (initList PriceRowsChild word) 29 word (.price PriceRowsChild.main) priceRowsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton priceRowsSlots priceRowsTag .collect passive
    vacant (haltList PriceRowsChild result) 22 result .collect priceRowsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run priceRowsSlots priceRowsTag .collect passive
    (base := PriceRowsChild.m) (host := priceRowsProgram) (fun _ => rfl) (steinerUnaryForestRankPriceMachine_run input)
  rw [first,last] at run
  exact run

private def priceRowsCollectRun (result : List SteinerForestArcPriceSymbol) (raw saved : List PriceRowsSymbol) :
    PriceRowsRun (priceRowsCfg (some .collect) raw saved 22 (result.map Sum.inr))
      (priceRowsCfg (some .next) raw ((priceRowsFrame result).reverse++saved) 32 []) (result.length+1) := by
  let W := result.map (Sum.inr : SteinerForestArcPriceSymbol → PriceRowsSymbol)
  let initial := priceRowsTapes raw saved 22 W
  let output := (priceRowsFrame result).reverse++saved
  have collect := priceRowsCollect.runAll (host := priceRowsProgram) rfl W initial rfl rfl
  have tapes : priceRowsCollect.afterTapes W [] initial = priceRowsTapes raw output 32 [] := by
    simp only [StackPrefixMove.afterTapes,priceRowsCollect,priceRowsMove,List.tail_nil,initial,
      priceRowsTapes,priceRowsPassive,output,priceRowsFrame,List.reverse_append,List.reverse_singleton,List.cons_append,
      List.append_assoc,W]
    funext slot
    by_cases source : slot = 22
    · subst slot
      rfl
    by_cases outputSlot : slot = 33
    · subst slot
      rfl
    by_cases scratch : slot = 32
    · subst slot
      rfl
    simp [source,outputSlot,scratch]
  rw [tapes] at collect
  change PriceRowsRun (priceRowsCfg (some .collect) raw saved 22 W) (priceRowsCfg (some .next) raw output 32 [])
    (W.length+1) at collect
  simpa only [W,output,List.length_map] using collect

private def priceRowsOutputRun (output : List PriceRowsSymbol) :
    PriceRowsRun (priceRowsCfg (some .output) [] output.reverse 32 []) (priceRowsCfg none [] [] 34 output)
      (output.length+1) := by
  let initial := priceRowsTapes [] output.reverse 32 []
  have transfer := priceRowsOutput.runAll (host := priceRowsProgram) rfl output.reverse initial rfl rfl
  have tapes : priceRowsOutput.afterTapes output.reverse [] initial = priceRowsTapes [] [] 34 output := by
    simp only [StackPrefixMove.afterTapes,priceRowsOutput,priceRowsMove,List.nil_append,List.tail_nil,List.reverse_reverse,
      initial,priceRowsTapes,priceRowsPassive]
    funext slot
    by_cases source : slot = 33
    · subst slot
      rfl
    by_cases destination : slot = 34
    · subst slot
      simp
    simp [Function.update_apply,source,destination]
  rw [tapes,List.length_reverse] at transfer
  exact transfer

private theorem priceRowsResult_length_le (row : SteinerForestDecodedPriceInput) :
    (steinerUnaryForestDecodedPriceAnswer row).length ≤ (encodeSteinerUnaryForestRankPrice row).length := by
  let arc := ((steinerForestNetworkIndex row.vertices row.height).symm row.left,
    (steinerForestNetworkIndex row.vertices row.height).symm row.right)
  let value := forestMetricArcPriceFromHops (fun e => hops row.graph.toFinset e.1 e.2) arc
  have bounded : value.getD 0 ≤ row.vertices := by
    dsimp only [value,forestMetricArcPriceFromHops]
    split
    · exact Nat.zero_le _
    · split
      · simp only [steinerBoundedMetricPrice,Fintype.card_fin,Option.filter_some]
        split <;> simp_all
      · exact Nat.zero_le _
  have resultSize : (encodeSteinerUnaryMetricPriceResult value).length ≤ row.vertices+1 := by
    cases weightEq : value with
    | none => simpa only [encodeSteinerUnaryMetricPriceResult,List.length_singleton] using Nat.succ_le_succ (Nat.zero_le row.vertices)
    | some weight =>
      cases weight with
      | zero => simpa only [encodeSteinerUnaryMetricPriceResult,List.length_singleton]
          using Nat.succ_le_succ (Nat.zero_le row.vertices)
      | succ cost =>
        change (List.replicate (cost+1) (Sum.inr (some true) : SteinerUnaryCappedRowsSymbol)).length+1 ≤ row.vertices+1
        rw [List.length_replicate]
        rw [weightEq] at bounded
        exact Nat.succ_le_succ bounded
  change ((encodeSteinerUnaryMetricPriceResult value).map
    (fun symbol : SteinerUnaryCappedRowsSymbol => (Sum.inr (Sum.inr symbol) : SteinerForestArcPriceSymbol))).length ≤ _
  rw [List.length_map,encodeSteinerUnaryForestRankPrice,List.length_append,encodeSteinerUnaryForestPriceGraph_length]
  omega

private theorem priceRowsCount_le (rows : List SteinerForestDecodedPriceInput) :
    rows.length ≤ (encodeSteinerUnaryForestPriceRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    simp only [List.length_cons,encodeSteinerUnaryForestPriceRows,List.flatMap_cons,List.length_append,
      priceRowsFrame,List.length_map] at *
    omega

/-- Every positive unary price fits inside its candidate word, including the shared graph cap. -/
theorem steinerUnaryForestPriceRowsAnswer_length_le (rows : List SteinerForestDecodedPriceInput) :
    (steinerUnaryForestPriceRowsAnswer rows).length ≤ (encodeSteinerUnaryForestPriceRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    have size := priceRowsResult_length_le row
    simp only [steinerUnaryForestPriceRowsAnswer,encodeSteinerUnaryForestPriceRows,List.flatMap_cons,List.length_append,
      priceRowsFrame,List.length_map,List.length_singleton] at *
    omega

private theorem priceRowsChildTime_mono (height : ℕ) : Monotone (steinerUnaryForestRankPriceTime height) := by
  intro a b fits
  have pair := steinerUnaryForestRankPairTime_mono height fits
  have decoded := steinerUnaryForestDecodedPriceTime_mono (Nat.add_le_add_right fits 1)
  unfold steinerUnaryForestRankPriceTime
  omega

private noncomputable def priceRowsLoop (height X : ℕ) (rows : List SteinerForestDecodedPriceInput)
    (fits : (encodeSteinerUnaryForestPriceRows rows).length ≤ X)
    (heights : ∀ row ∈ rows, row.height = height) (archive : List PriceRowsSymbol) :
    PriceRowsRun (priceRowsCfg (some .next) (encodeSteinerUnaryForestPriceRows rows) archive 32 [])
      (priceRowsCfg (some .output) [] ((steinerUnaryForestPriceRowsAnswer rows).reverse++archive) 32 [])
      (3*(encodeSteinerUnaryForestPriceRows rows).length+rows.length*(steinerUnaryForestRankPriceTime height X+1)+1) := by
  induction rows generalizing archive with
  | nil =>
    simp only [encodeSteinerUnaryForestPriceRows,steinerUnaryForestPriceRowsAnswer,List.flatMap_nil,List.reverse_nil,
      List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
    exact priceRowsOne (by rfl)
  | cons row rows ih =>
    let input := encodeSteinerUnaryForestRankPrice row
    let output := steinerUnaryForestDecodedPriceAnswer row
    let rest := encodeSteinerUnaryForestPriceRows rows
    let accumulated := (priceRowsFrame output).reverse++archive
    have shape : (encodeSteinerUnaryForestPriceRows (row::rows)).length = input.length+1+rest.length := by
      simp only [encodeSteinerUnaryForestPriceRows,List.flatMap_cons,priceRowsFrame,List.length_append,
        List.length_map,List.length_singleton,input,rest]
    have tailFits : rest.length ≤ X := by omega
    have inputFits : input.length ≤ X := by omega
    have heightEq := heights row List.mem_cons_self
    have prepare := priceRowsPrepare input rest archive
    have evaluate := priceRowsEvaluate row rest archive
    have collect := priceRowsCollectRun output rest archive
    have more := ih tailFits (fun next mem => heights next (List.mem_cons_of_mem _ mem)) accumulated
    have run := priceRowsThen (priceRowsThen (priceRowsThen prepare evaluate) collect) more
    simp only [steinerUnaryForestPriceRowsAnswer,List.flatMap_cons,List.reverse_append,List.append_assoc]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    have localTime := priceRowsChildTime_mono height inputFits
    have localSize := priceRowsResult_length_le row
    change output.length ≤ input.length at localSize
    change 2*input.length+3+steinerUnaryForestRankPriceTime row.height input.length+(output.length+1)+
      (3*rest.length+rows.length*(steinerUnaryForestRankPriceTime height X+1)+1) ≤ _
    rw [heightEq,shape,List.length_cons,Nat.add_mul rows.length 1,one_mul]
    omega

/-- The stream clock charges a polynomial child time at the whole frame length for every packet. -/
def steinerUnaryForestPriceRowsTime (height X : ℕ) := X*(steinerUnaryForestRankPriceTime height X+5)+2

/-- A native loop consumes every packet and returns the classified metric weights in order. -/
noncomputable def steinerUnaryForestPriceRowsMachine_run (height : ℕ) (rows : List SteinerForestDecodedPriceInput)
    (heights : ∀ row ∈ rows, row.height = height) :
    let raw := encodeSteinerUnaryForestPriceRows rows
    TM2OutputsInTime steinerUnaryForestPriceRowsMachine raw (some (steinerUnaryForestPriceRowsAnswer rows))
      (steinerUnaryForestPriceRowsTime height raw.length) := by
  let raw := encodeSteinerUnaryForestPriceRows rows
  let output := steinerUnaryForestPriceRowsAnswer rows
  let X := raw.length
  have loop := priceRowsLoop height X rows le_rfl heights []
  rw [List.append_nil] at loop
  have finish := priceRowsOutputRun output
  have run := priceRowsThen loop finish
  change PriceRowsRun (initList _ raw) (haltList _ output) _
  rw [priceRowsInit,priceRowsHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have count : rows.length ≤ X := priceRowsCount_le rows
  have work := Nat.mul_le_mul_right (steinerUnaryForestRankPriceTime height X+1) count
  have length : output.length ≤ X := steinerUnaryForestPriceRowsAnswer_length_le rows
  change 3*X+rows.length*(steinerUnaryForestRankPriceTime height X+1)+1+(output.length+1) ≤
    steinerUnaryForestPriceRowsTime height X
  simp only [steinerUnaryForestPriceRowsTime,Nat.mul_add] at *
  omega

private theorem priceRowsChildTime_eval (height X : ℕ) :
    (steinerUnaryForestRankPriceMachine_polytime height).time.eval X = steinerUnaryForestRankPriceTime height X := by
  simp only [steinerUnaryForestRankPriceMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryForestRankPairTime_eval,steinerUnaryForestDecodedPriceTime_eval,
    steinerUnaryForestRankPriceTime]

/-- An explicit native transition polynomial for the full stream at any fixed height. -/
noncomputable def steinerUnaryForestPriceRowsMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun input : {rows : List SteinerForestDecodedPriceInput // ∀ row ∈ rows, row.height = height} =>
        encodeSteinerUnaryForestPriceRows input.val)
      id (fun input => steinerUnaryForestPriceRowsAnswer input.val) where
  tm := steinerUnaryForestPriceRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*((steinerUnaryForestRankPriceMachine_polytime height).time+Polynomial.C 5)+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,priceRowsChildTime_eval,steinerUnaryForestPriceRowsTime]
      using steinerUnaryForestPriceRowsMachine_run height input.val input.property

/-- All original canonical pairs carry the same graph and fixed forest height. -/
def steinerUnaryForestPriceRowsForGraph {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    List SteinerForestDecodedPriceInput :=
  (steinerAllArcQueries (steinerForestNetworkSize n height)).map fun arc => ⟨n,height,graph,arc.1,arc.2⟩

/-- The packet builder's output is the exact input to the complete price stream evaluation. -/
theorem encodeSteinerUnaryForestPriceRowsForGraph_eq {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    encodeSteinerUnaryForestPriceRows (steinerUnaryForestPriceRowsForGraph height graph) =
      steinerUnaryForestPriceFramesAnswer (steinerUnaryForestPriceFramesForGraph height graph) := by
  rw [steinerUnaryForestPriceFramesForGraph_exact]
  simp only [encodeSteinerUnaryForestPriceRows,steinerUnaryForestPriceRowsForGraph,List.flatMap_map]
  rfl

/-- Each position of the output gives the exact copied metric weight or absence in the typed forest. -/
theorem steinerUnaryForestPriceRowsAnswer_graph {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph) =
      (steinerAllArcQueries (steinerForestNetworkSize n height)).flatMap (fun ranks =>
        let labels := steinerForestNetworkIndex n height
        let arc := (labels.symm ranks.1,labels.symm ranks.2)
        let weight := if arc ∈ (heightForest graph.toFinset height).map (forestNetworkCopy.prodMap forestNetworkCopy)
          then some (forestNetworkWeight graph.toFinset arc) else none
        ((encodeSteinerUnaryMetricPriceResult weight).map (fun symbol => Sum.inr (Sum.inr (Sum.inr symbol))))++[Sum.inl ()]) := by
  simp only [steinerUnaryForestPriceRowsAnswer,steinerUnaryForestPriceRowsForGraph,List.flatMap_map]
  apply congrArg (List.flatMap · (steinerAllArcQueries (steinerForestNetworkSize n height)))
  funext ranks
  rw [priceRowsFrame,steinerUnaryForestDecodedPriceAnswer_weight,List.map_map]
  rfl

/-- Native evaluation of the packet stream checks every canonical copied forest pair. -/
noncomputable def steinerUnaryForestPriceRowsMachine_run_graph {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := steinerUnaryForestPriceFramesAnswer (steinerUnaryForestPriceFramesForGraph height graph)
    TM2OutputsInTime steinerUnaryForestPriceRowsMachine raw
      (some (steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)))
      (steinerUnaryForestPriceRowsTime height raw.length) := by
  have uniform : ∀ row ∈ steinerUnaryForestPriceRowsForGraph height graph, row.height = height := by
    intro row present
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have run := steinerUnaryForestPriceRowsMachine_run height (steinerUnaryForestPriceRowsForGraph height graph) uniform
  rw [encodeSteinerUnaryForestPriceRowsForGraph_eq] at run
  exact run

end OnlineReachabilityPreservers
