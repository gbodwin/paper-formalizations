import OnlineReachabilityPreservers.SteinerUnaryForestGraphPacketsMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Compute a candidate price from one shared graph and its original query endpoints. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The original graph and cap appear once before the history and price rows. -/
def encodeSteinerUnaryForestSharedPrice {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) : List SteinerForestArcPriceSymbol :=
  encodeSteinerUnaryForestGraphPackets (steinerForestGraphPacketsOfGraph graph history price)

private abbrev SharedPriceFrame := steinerUnaryForestGraphPacketsMachine
private abbrev SharedPriceLookup := steinerUnaryForestArcPriceMachine
private abbrev SharedPriceSymbol := SteinerForestArcPriceSymbol

private instance : Fintype SharedPriceFrame.Λ := SharedPriceFrame.ΛFin
private instance : Fintype SharedPriceFrame.σ := SharedPriceFrame.σFin
private instance : Fintype SharedPriceLookup.Λ := SharedPriceLookup.ΛFin
private instance : Fintype SharedPriceLookup.σ := SharedPriceLookup.σFin

private inductive SharedPriceLabel where
  | frame (label : SharedPriceFrame.Λ)
  | price (label : SharedPriceLookup.Λ)
  | finish
  deriving Fintype

private abbrev SharedPriceRegister := SharedPriceFrame.σ × SharedPriceLookup.σ
private abbrev SharedPriceTapes := Fin 27 → List SharedPriceSymbol
private abbrev SharedPriceCode := StackMachineTag.Program (Fin 27) SharedPriceSymbol SharedPriceLabel SharedPriceRegister

private def sharedPriceInitial : SharedPriceRegister := (SharedPriceFrame.initialState,SharedPriceLookup.initialState)

private def sharedPriceFrameSlots : Fin 7 ↪ Fin 27 where
  toFun := ![26,0,1,2,3,4,23]
  inj' := by intro a b equal; fin_cases a <;> fin_cases b <;> simp_all

private def sharedPriceLookupSlots : Fin 26 ↪ Fin 27 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 27 → ℕ) same)

private def sharedPriceFrameTag :
    StackMachineTag SharedPriceSymbol SharedPriceSymbol SharedPriceFrame.Λ SharedPriceLabel SharedPriceFrame.σ SharedPriceRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister r := (r,SharedPriceLookup.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sharedPriceLookupTag :
    StackMachineTag SharedPriceSymbol SharedPriceSymbol SharedPriceLookup.Λ SharedPriceLabel SharedPriceLookup.σ SharedPriceRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .price
  writeRegister r := (SharedPriceFrame.initialState,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sharedPriceProgram : SharedPriceLabel → SharedPriceCode
  | .frame label => StackIndexEmbedding.statement sharedPriceFrameSlots
      (sharedPriceFrameTag.returningStatement (.price SharedPriceLookup.main) (SharedPriceFrame.m label))
  | .price label => StackIndexEmbedding.statement sharedPriceLookupSlots
      (sharedPriceLookupTag.returningStatement .finish (SharedPriceLookup.m label))
  | .finish => load (fun _ => sharedPriceInitial) halt

/-- Pass the generated packet stream directly to the native forest price calculation. -/
abbrev steinerUnaryForestSharedPriceMachine : FinTM2 where
  K := Fin 27
  k₀ := 26
  k₁ := 22
  Γ _ := SharedPriceSymbol
  Λ := SharedPriceLabel
  σ := SharedPriceRegister
  m := sharedPriceProgram
  main := .frame SharedPriceFrame.main
  initialState := sharedPriceInitial

private def sharedPriceEmpty : SharedPriceTapes := fun _ => []

private def sharedPriceCfg (label : Option SharedPriceLabel) (slot : Fin 27) (word : List SharedPriceSymbol) :
    steinerUnaryForestSharedPriceMachine.Cfg :=
  ⟨label,sharedPriceInitial,Function.update sharedPriceEmpty slot word⟩

private abbrev SharedPriceRun (a b : steinerUnaryForestSharedPriceMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestSharedPriceMachine.step a (some b) clock

private def sharedPriceThen {a b c : steinerUnaryForestSharedPriceMachine.Cfg} {x y : ℕ}
    (first : SharedPriceRun a b x) (next : SharedPriceRun b c y) : SharedPriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def sharedPriceWithin {a b : steinerUnaryForestSharedPriceMachine.Cfg} {x y : ℕ}
    (run : SharedPriceRun a b x) (fits : x ≤ y) : SharedPriceRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem sharedPriceInit (word : List SharedPriceSymbol) :
    initList steinerUnaryForestSharedPriceMachine word = sharedPriceCfg (some (.frame SharedPriceFrame.main)) 26 word := by
  apply congrArg (fun tapes : SharedPriceTapes =>
    (⟨some (.frame SharedPriceFrame.main),sharedPriceInitial,tapes⟩ : steinerUnaryForestSharedPriceMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem sharedPriceDone (word : List SharedPriceSymbol) :
    haltList steinerUnaryForestSharedPriceMachine word = sharedPriceCfg none 22 word := by
  apply congrArg (fun tapes : SharedPriceTapes => (⟨none,sharedPriceInitial,tapes⟩ : steinerUnaryForestSharedPriceMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def sharedPriceFinish (word : List SharedPriceSymbol) :
    SharedPriceRun (sharedPriceCfg (some .finish) 22 word) (sharedPriceCfg none 22 word) 1 := ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def sharedPriceFrameRun {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    let input := encodeSteinerUnaryForestSharedPrice graph history price
    let output := encodeSteinerUnaryForestArcPrice graph history price
    SharedPriceRun (sharedPriceCfg (some (.frame SharedPriceFrame.main)) 26 input)
      (sharedPriceCfg (some (.price SharedPriceLookup.main)) 23 output) (3*input.length^2+14*input.length+5) := by
  let input := encodeSteinerUnaryForestSharedPrice graph history price
  let output := encodeSteinerUnaryForestArcPrice graph history price
  let next : SharedPriceLabel := .price SharedPriceLookup.main
  have vacant (port : Fin 7) : sharedPriceEmpty (sharedPriceFrameSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton sharedPriceFrameSlots sharedPriceFrameTag next sharedPriceEmpty vacant rfl
    (initList SharedPriceFrame input) 0 input (.frame SharedPriceFrame.main) sharedPriceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton sharedPriceFrameSlots sharedPriceFrameTag next sharedPriceEmpty vacant rfl
    (haltList SharedPriceFrame output) 6 output next sharedPriceInitial rfl rfl (fun _ => rfl)
  have framed : TM2OutputsInTime SharedPriceFrame input (some output) (3*input.length^2+14*input.length+5) :=
    steinerUnaryForestGraphPacketsMachine_run_graph graph history price
  have run := StackIndexEmbedding.mountedReturn_run sharedPriceFrameSlots sharedPriceFrameTag next sharedPriceEmpty
    (base := SharedPriceFrame.m) (host := sharedPriceProgram) (fun _ => rfl) framed
  rw [first,last] at run
  exact run

private noncomputable def sharedPriceLookupRun {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    let input := encodeSteinerUnaryForestArcPrice graph history price
    let output := steinerUnaryForestArcPriceAnswer graph history price
    SharedPriceRun (sharedPriceCfg (some (.price SharedPriceLookup.main)) 23 input)
      (sharedPriceCfg (some .finish) 22 output) (steinerUnaryForestArcPriceTime input.length) := by
  let input := encodeSteinerUnaryForestArcPrice graph history price
  let output := steinerUnaryForestArcPriceAnswer graph history price
  have vacant (port : Fin 26) : sharedPriceEmpty (sharedPriceLookupSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton sharedPriceLookupSlots sharedPriceLookupTag .finish sharedPriceEmpty vacant rfl
    (initList SharedPriceLookup input) 23 input (.price SharedPriceLookup.main) sharedPriceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton sharedPriceLookupSlots sharedPriceLookupTag .finish sharedPriceEmpty vacant rfl
    (haltList SharedPriceLookup output) 22 output .finish sharedPriceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run sharedPriceLookupSlots sharedPriceLookupTag .finish sharedPriceEmpty
    (base := SharedPriceLookup.m) (host := sharedPriceProgram) (fun _ => rfl)
    (steinerUnaryForestArcPriceMachine_run graph history price)
  rw [first,last] at run
  exact run

/-- The shared frame has polynomial size in the original graph and the number of requested history pairs. -/
theorem encodeSteinerUnaryForestSharedPrice_length_le {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    (encodeSteinerUnaryForestSharedPrice graph history price).length ≤
      (encodeSteinerUnaryGraphHopCodes graph).length+n+(history.length+1)*(2*n+2)+4 :=
  encodeSteinerUnaryForestGraphPackets_graph_length_le graph history price

/-- The price answer fits within the quadratic size cap of the framed packets. -/
theorem steinerUnaryForestSharedPriceAnswer_length_le {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    let X := (encodeSteinerUnaryForestSharedPrice graph history price).length
    (steinerUnaryForestArcPriceAnswer graph history price).length ≤ X^2+3*X := by
  have output := steinerUnaryForestArcPriceAnswer_length_le graph history price
  have packets := steinerUnaryForestGraphPacketsAnswer_length_le (steinerForestGraphPacketsOfGraph graph history price)
  rw [steinerUnaryForestGraphPacketsAnswer_graph] at packets
  exact output.trans packets

/-- Run the packet framer, then the exact costed graph queries and the history gate. -/
def steinerUnaryForestSharedPriceTime (X : ℕ) : ℕ :=
  3*X^2+14*X+5+steinerUnaryForestArcPriceTime (X^2+3*X)+1

/-- The native computation reuses one original graph frame and returns the exact classified price. -/
noncomputable def steinerUnaryForestSharedPriceMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    let word := encodeSteinerUnaryForestSharedPrice graph history price
    TM2OutputsInTime steinerUnaryForestSharedPriceMachine word (some (steinerUnaryForestArcPriceAnswer graph history price))
      (steinerUnaryForestSharedPriceTime word.length) := by
  let word := encodeSteinerUnaryForestSharedPrice graph history price
  let packets := encodeSteinerUnaryForestArcPrice graph history price
  let answer := steinerUnaryForestArcPriceAnswer graph history price
  have packed := sharedPriceFrameRun graph history price
  have solved := sharedPriceLookupRun graph history price
  have finished := sharedPriceFinish answer
  have actual := sharedPriceThen (sharedPriceThen packed solved) finished
  change SharedPriceRun (initList _ _) (haltList _ _) _
  rw [sharedPriceInit,sharedPriceDone]
  apply sharedPriceWithin actual
  have size : packets.length ≤ word.length^2+3*word.length := by
    have bound := steinerUnaryForestGraphPacketsAnswer_length_le (steinerForestGraphPacketsOfGraph graph history price)
    rw [steinerUnaryForestGraphPacketsAnswer_graph] at bound
    exact bound
  have time := steinerUnaryForestArcPriceTime_mono size
  change 3*word.length^2+14*word.length+5+steinerUnaryForestArcPriceTime packets.length+1 ≤
    steinerUnaryForestSharedPriceTime word.length
  unfold steinerUnaryForestSharedPriceTime
  omega

/-- One shared graph frame has a uniform polynomial transition certificate. -/
noncomputable def steinerUnaryForestSharedPriceMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × (Fin n × Fin n) =>
        encodeSteinerUnaryForestSharedPrice input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestArcPriceAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestSharedPriceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let packed := X^2+Polynomial.C 3*X
    Polynomial.C 3*X^2+Polynomial.C 14*X+Polynomial.C 5+
      steinerUnaryForestArcPriceMachine_polytime.time.comp packed+Polynomial.C 1
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryForestArcPriceTime_eval,steinerUnaryForestSharedPriceTime]
      using steinerUnaryForestSharedPriceMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- On one selected structural arc the shared frame gives the exact local forest price. -/
noncomputable def steinerUnaryForestSharedPriceMachine_run_forest {n h : ℕ} (graph : List (Fin n × Fin n))
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) (history : List (Fin n × Fin n))
    (selected : forestMetricArcQueries arc = some history) :
    let word := encodeSteinerUnaryForestSharedPrice graph history (forestMetricArcEndpoints arc)
    TM2OutputsInTime steinerUnaryForestSharedPriceMachine word
      (some ((encodeSteinerUnaryMetricPriceResult
        (forestMetricArcPriceFromHops (fun e => hops graph.toFinset e.1 e.2) arc)).map
          (fun raw => Sum.inr (Sum.inr raw)))) (steinerUnaryForestSharedPriceTime word.length) := by
  simpa only [steinerUnaryForestArcPriceAnswer_forest graph arc history selected] using
    steinerUnaryForestSharedPriceMachine_run graph history (forestMetricArcEndpoints arc)

/-- A selected structural arc needs at most one endpoint row per level plus its final price row. -/
theorem encodeSteinerUnaryForestSharedPrice_forest_length_le {n h : ℕ} (graph : List (Fin n × Fin n))
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) (history : List (Fin n × Fin n))
    (selected : forestMetricArcQueries arc = some history) :
    (encodeSteinerUnaryForestSharedPrice graph history (forestMetricArcEndpoints arc)).length ≤
      (encodeSteinerUnaryGraphHopCodes graph).length+n+(h+1)*(2*n+2)+4 := by
  apply (encodeSteinerUnaryForestSharedPrice_length_le graph history (forestMetricArcEndpoints arc)).trans
  have bound := forestMetricArcQueries_length_le arc selected
  gcongr

end OnlineReachabilityPreservers
