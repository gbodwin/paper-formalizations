import OnlineReachabilityPreservers.SteinerUnarySccConnectorTreesMachine
import OnlineReachabilityPreservers.SteinerUnarySccLabelTableMachine
import OnlineReachabilityPreservers.SteinerUnarySccOrientationMachine

/-! Prepare the two native graph words, then run the SCC connector trees with a supplied table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccConnectorGraphRaw := SteinerUnaryCappedRowsSymbol
private abbrev SccConnectorGraphSymbol := SteinerGraphSeedStartSymbol
private abbrev SccConnectorGraphWord := List SccConnectorGraphSymbol
private abbrev SccConnectorGraphOrient := steinerUnarySccOrientationMachine
private abbrev SccConnectorGraphTrees := steinerUnarySccConnectorTreesMachine
private def sccConnectorGraphWire (symbol : SccConnectorGraphRaw) : SccConnectorGraphSymbol := Sum.inr (Sum.inr symbol)
private def sccConnectorGraphRead : SccConnectorGraphSymbol → Option SccConnectorGraphRaw
  | .inr (.inr symbol) => some symbol
  | _ => none

private instance : Fintype SccConnectorGraphSymbol := SccConnectorGraphTrees.Γk₀Fin
private instance : Fintype SccConnectorGraphOrient.Λ := SccConnectorGraphOrient.ΛFin
private instance : Fintype SccConnectorGraphOrient.σ := SccConnectorGraphOrient.σFin
private instance : Fintype SccConnectorGraphTrees.Λ := SccConnectorGraphTrees.ΛFin
private instance : Fintype SccConnectorGraphTrees.σ := SccConnectorGraphTrees.σFin

private inductive SccConnectorGraphLabel where
  | orient (state : SccConnectorGraphOrient.Λ)
  | trees (state : SccConnectorGraphTrees.Λ)
  | finish
  deriving Fintype

private abbrev SccConnectorGraphRegister := SccConnectorGraphOrient.σ × SccConnectorGraphTrees.σ
private abbrev SccConnectorGraphCode := StackMachineTag.Program (Fin 44) SccConnectorGraphSymbol
  SccConnectorGraphLabel SccConnectorGraphRegister
private def sccConnectorGraphInitial : SccConnectorGraphRegister := (SccConnectorGraphOrient.initialState,SccConnectorGraphTrees.initialState)

private def sccConnectorGraphPorts : Fin 14 → Fin 44 := ![3,1,2,4,6,5,7,8,9,10,11,12,13,40]
private def sccConnectorGraphSlots : Fin 14 ↪ Fin 44 where
  toFun := sccConnectorGraphPorts
  inj' := by
    change ∀ a b : Fin 14, sccConnectorGraphPorts a=sccConnectorGraphPorts b → a=b
    decide

private def sccConnectorGraphOrientTag : StackMachineTag SccConnectorGraphRaw SccConnectorGraphSymbol
    SccConnectorGraphOrient.Λ SccConnectorGraphLabel SccConnectorGraphOrient.σ SccConnectorGraphRegister where
  writeSymbol := sccConnectorGraphWire
  readSymbol := sccConnectorGraphRead
  writeRegister reg := (reg,SccConnectorGraphTrees.initialState)
  readRegister := Prod.fst
  writeLabel := .orient
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccConnectorGraphTreesTag : StackMachineTag SccConnectorGraphSymbol SccConnectorGraphSymbol
    SccConnectorGraphTrees.Λ SccConnectorGraphLabel SccConnectorGraphTrees.σ SccConnectorGraphRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister reg := (SccConnectorGraphOrient.initialState,reg)
  readRegister := Prod.snd
  writeLabel := .trees
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccConnectorGraphProgram : SccConnectorGraphLabel → SccConnectorGraphCode
  | .orient state => StackIndexEmbedding.statement sccConnectorGraphSlots <|
      sccConnectorGraphOrientTag.returningStatement (.trees SccConnectorGraphTrees.main) (SccConnectorGraphOrient.m state)
  | .trees state => sccConnectorGraphTreesTag.returningStatement .finish (SccConnectorGraphTrees.m state)
  | .finish => halt

/-- Build canonical graph inputs from one original graph and then use the supplied label table. -/
abbrev steinerUnarySccConnectorGraphMachine : FinTM2 where
  K := Fin 44
  k₀ := 5
  k₁ := 42
  Γ _ := SccConnectorGraphSymbol
  Λ := SccConnectorGraphLabel
  σ := SccConnectorGraphRegister
  m := sccConnectorGraphProgram
  main := .orient SccConnectorGraphOrient.main
  initialState := sccConnectorGraphInitial

private abbrev SccConnectorGraphHost := steinerUnarySccConnectorGraphMachine
private abbrev SccConnectorGraphTapes := Fin 44 → SccConnectorGraphWord
private structure SccConnectorGraphFields where
  table : SccConnectorGraphWord := []
  forward : SccConnectorGraphWord := []
  raw : SccConnectorGraphWord := []
  backward : SccConnectorGraphWord := []
  answer : SccConnectorGraphWord := []
private def sccConnectorGraphTapes (f : SccConnectorGraphFields) : SccConnectorGraphTapes :=
  fun port => if port=0 then f.table else if port=3 then f.forward else if port=5 then f.raw
    else if port=40 then f.backward else if port=42 then f.answer else []
private def sccConnectorGraphCfg (label : Option SccConnectorGraphLabel) (f : SccConnectorGraphFields) : SccConnectorGraphHost.Cfg :=
  ⟨label,sccConnectorGraphInitial,sccConnectorGraphTapes f⟩
private abbrev SccConnectorGraphRun (first last : SccConnectorGraphHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccConnectorGraphHost.step first (some last) ticks

/-- The supplied table and the original graph are on tapes zero and five. -/
def steinerUnarySccConnectorGraphStart (table graph : SccConnectorGraphWord) : steinerUnarySccConnectorGraphMachine.Cfg :=
  sccConnectorGraphCfg (some (.orient SccConnectorGraphOrient.main)) {table,raw := graph}

/-- Return exact connector rows and both canonical graph words, alongside the table continuation. -/
def steinerUnarySccConnectorGraphHalted (table forward backward answer : SccConnectorGraphWord) :
    steinerUnarySccConnectorGraphMachine.Cfg := sccConnectorGraphCfg none {table,forward,backward,answer}

private def sccConnectorGraphThen {first middle last : SccConnectorGraphHost.Cfg} {x y : ℕ}
    (before : SccConnectorGraphRun first middle x) (after : SccConnectorGraphRun middle last y) :
    SccConnectorGraphRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccConnectorGraphOrientTapes (f : SccConnectorGraphFields) (t : Fin 14 → List SccConnectorGraphRaw)
    (active : ∀ i, (t i).map sccConnectorGraphWire = sccConnectorGraphTapes f (sccConnectorGraphSlots i)) :
    StackIndexEmbedding.tapesAt sccConnectorGraphSlots (fun i => (t i).map sccConnectorGraphWire)
      (sccConnectorGraphTapes {table := f.table,answer := f.answer}) = sccConnectorGraphTapes f := by
  funext port
  by_cases used : ∃ i, sccConnectorGraphSlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,active]
  · have outside (i : Fin 14) : sccConnectorGraphSlots i≠port := fun same => used ⟨i,same⟩
    have noForward : port≠3 := (outside 0).symm
    have noRaw : port≠5 := (outside 5).symm
    have noBackward : port≠40 := (outside 13).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccConnectorGraphTapes,noForward,noRaw,noBackward,ite_false]

private noncomputable def sccConnectorGraphRunOrient {n : ℕ} (graph : List (Fin n × Fin n)) (table : SccConnectorGraphWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let forward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries graph.toFinset)
    let backward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs graph.toFinset))
    SccConnectorGraphRun (steinerUnarySccConnectorGraphStart table raw)
      (sccConnectorGraphCfg (some (.trees SccConnectorGraphTrees.main)) {table,forward,backward})
      (steinerUnarySccOrientationClock.eval raw.length) := by
  intro raw forward backward
  let first := initList SccConnectorGraphOrient (encodeSteinerUnaryGraphHopCodes graph)
  let last := steinerUnarySccOrientationHalted (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset))
    (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries (reverseArcs graph.toFinset)))
  let extra := sccConnectorGraphTapes {table}
  let next := SccConnectorGraphLabel.trees SccConnectorGraphTrees.main
  let mount := StackIndexEmbedding.mountedReturn sccConnectorGraphSlots sccConnectorGraphOrientTag next extra
  have native := StackIndexEmbedding.mountedReturn_run sccConnectorGraphSlots sccConnectorGraphOrientTag next extra
    (base := SccConnectorGraphOrient.m) (host := sccConnectorGraphProgram) (fun _ => rfl) (steinerUnarySccOrientationMachine_run graph)
  have entered : mount first=steinerUnarySccConnectorGraphStart table raw := by
    apply congrArg (fun t : SccConnectorGraphTapes => (⟨some (.orient SccConnectorGraphOrient.main),sccConnectorGraphInitial,t⟩ :
      SccConnectorGraphHost.Cfg))
    apply sccConnectorGraphOrientTapes {table,raw} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccConnectorGraphCfg (some next) {table,forward,backward} := by
    apply congrArg (fun t : SccConnectorGraphTapes => (⟨some next,sccConnectorGraphInitial,t⟩ : SccConnectorGraphHost.Cfg))
    apply sccConnectorGraphOrientTapes {table,forward,backward} last.stk
    intro i
    fin_cases i <;> rfl
  change SccConnectorGraphRun (mount first) (mount last)
      (steinerUnarySccOrientationClock.eval (encodeSteinerUnaryGraphHopCodes graph).length) at native
  rw [entered,returned] at native
  simpa only [raw,steinerUnarySccConnectorGraphWord,List.length_map] using native

private noncomputable def sccConnectorGraphRunTrees {table forward backward suffix answer : SccConnectorGraphWord} {bound : ℕ}
    (run : EvalsToInTime SccConnectorGraphTrees.step (steinerUnarySccConnectorTreesStart table forward backward)
      (some (steinerUnarySccConnectorTreesHalted suffix forward backward answer)) bound) :
    SccConnectorGraphRun (sccConnectorGraphCfg (some (.trees SccConnectorGraphTrees.main)) {table,forward,backward})
      (sccConnectorGraphCfg (some .finish) {table := suffix,forward,backward,answer}) bound := by
  let first := steinerUnarySccConnectorTreesStart table forward backward
  let last := steinerUnarySccConnectorTreesHalted suffix forward backward answer
  let mount := sccConnectorGraphTreesTag.returningConfiguration (K := Fin 44) .finish
  have native := sccConnectorGraphTreesTag.evaluationReturning .finish (base := SccConnectorGraphTrees.m)
    (host := sccConnectorGraphProgram) (fun _ => rfl) run
  have entered : mount first=sccConnectorGraphCfg (some (.trees SccConnectorGraphTrees.main)) {table,forward,backward} := by
    apply congrArg (fun t : SccConnectorGraphTapes => (⟨some (.trees SccConnectorGraphTrees.main),sccConnectorGraphInitial,t⟩ :
      SccConnectorGraphHost.Cfg))
    funext i
    change (first.stk i).map id = _
    rw [List.map_id]
    fin_cases i <;> rfl
  have returned : mount last=sccConnectorGraphCfg (some .finish) {table := suffix,forward,backward,answer} := by
    apply congrArg (fun t : SccConnectorGraphTapes => (⟨some .finish,sccConnectorGraphInitial,t⟩ : SccConnectorGraphHost.Cfg))
    funext i
    change (last.stk i).map id = _
    rw [List.map_id]
    fin_cases i <;> rfl
  change SccConnectorGraphRun (mount first) (mount last) bound at native
  rw [entered,returned] at native
  exact native

private theorem sccConnectorGraphClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The two normalized graph words and original label table have polynomial total size. -/
noncomputable def steinerUnarySccConnectorGraphClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccOrientationClock+steinerUnarySccConnectorTreesClock.comp (Polynomial.C 2*X+Polynomial.C 4*X^3)+Polynomial.C 1

/-- Compute exact connector lists on one original graph and its supplied canonical component table. -/
noncomputable def steinerUnarySccConnectorGraphMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : SccConnectorGraphWord) :
    let G := graph.toFinset
    let raw := steinerUnarySccConnectorGraphWord graph
    let table := steinerUnarySccLabelTableAnswer graph
    let forward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let backward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
    let result := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    let size := raw.length+table.length
    SccConnectorGraphRun (steinerUnarySccConnectorGraphStart (table++steinerGraphSeedEarlyDivider::suffix) raw)
      (steinerUnarySccConnectorGraphHalted suffix forward backward result) (steinerUnarySccConnectorGraphClock.eval size) := by
  intro G raw table forward backward result size
  let queue := table++steinerGraphSeedEarlyDivider::suffix
  have orient := sccConnectorGraphRunOrient graph queue
  have trees := sccConnectorGraphRunTrees (steinerUnarySccConnectorTreesMachine_run G suffix)
  have finish : SccConnectorGraphRun (sccConnectorGraphCfg (some .finish) {table := suffix,forward,backward,answer := result})
      (steinerUnarySccConnectorGraphHalted suffix forward backward result) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := sccConnectorGraphThen (sccConnectorGraphThen orient trees) finish
  have forwardBound : forward.length≤raw.length+2*raw.length^3 := by
    simpa only [forward,G,raw,steinerUnarySccConnectorGraphWord,List.length_map] using steinerUnaryCanonicalGraphWord_length_le graph
  have equalRaw : (encodeSteinerUnaryGraphHopCodes (graph.map Prod.swap)).length=(encodeSteinerUnaryGraphHopCodes graph).length := by
    rw [← steinerUnaryReverseGraphAnswer_fin graph]
    exact steinerUnaryReverseGraphAnswer_length (n,graph.map steinerUnaryArcValues)
  have backwardBound : backward.length≤raw.length+2*raw.length^3 := by
    have bound := steinerUnaryCanonicalGraphWord_length_le (graph.map Prod.swap)
    dsimp only at bound
    rw [toFinset_map_swap_reverseArcs,equalRaw] at bound
    simpa only [backward,G,raw,steinerUnarySccConnectorGraphWord,List.length_map] using bound
  have rawFits : raw.length≤size := Nat.le_add_right _ _
  have cubes : raw.length^3≤size^3 := Nat.pow_le_pow_left rawFits _
  have fields : forward.length+backward.length+table.length≤2*size+4*size^3 := by
    change forward.length+backward.length+table.length≤2*(raw.length+table.length)+4*size^3
    omega
  have orientation := sccConnectorGraphClockMono steinerUnarySccOrientationClock rawFits
  have assembly := sccConnectorGraphClockMono steinerUnarySccConnectorTreesClock fields
  change SccConnectorGraphRun (steinerUnarySccConnectorGraphStart queue raw)
    (steinerUnarySccConnectorGraphHalted suffix forward backward result)
    (steinerUnarySccOrientationClock.eval raw.length+steinerUnarySccConnectorTreesClock.eval (forward.length+backward.length+table.length)+1) at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccConnectorGraphClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.add_le_add orientation assembly) _

end OnlineReachabilityPreservers
