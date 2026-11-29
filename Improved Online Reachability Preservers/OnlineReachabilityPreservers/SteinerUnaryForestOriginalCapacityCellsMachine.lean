import OnlineReachabilityPreservers.SteinerUnaryForestOriginalCapacitiesMachine
import OnlineReachabilityPreservers.SteinerUnarySignedCapacityCellsMachine

/-! Produce the dense capacity words directly from the native original trace. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private theorem capacityCellProduct_at {A B : Type*} (sources : List A) (targets : List B) (source target : ℕ)
    (valid : target < targets.length) :
    (sources.product targets)[target+targets.length*source]? =
      (sources[source]?).bind (fun u => (targets[target]?).map (Prod.mk u)) := by
  induction sources generalizing source with
  | nil => rfl
  | cons u sources ih =>
    cases source with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,List.getElem?_cons_zero,List.product,List.flatMap_cons]
      rw [List.getElem?_append_left (by simpa only [List.length_map] using valid),List.getElem?_map]
      rfl
    | succ source =>
      change ((targets.map (Prod.mk u)) ++ sources.product targets)[target+targets.length*(source+1)]? =
        (sources[source]?).bind _
      have fits : (targets.map (Prod.mk u)).length ≤ target+targets.length*(source+1) := by
        simp only [List.length_map,Nat.mul_succ]
        omega
      rw [List.getElem?_append_right fits,List.length_map]
      have address : target+targets.length*(source+1)-targets.length = target+targets.length*source := by
        rw [Nat.mul_succ]
        omega
      rw [address]
      exact ih source

/-- The native row enumeration uses the source as the major coordinate and the target as the minor coordinate. -/
theorem steinerAllArcQueries_getElem?_rowMajor {n : ℕ} (source target : Fin n) :
    (steinerAllArcQueries n)[target.val+n*source.val]? = some (source,target) := by
  have get (i : Fin n) : (List.finRange n)[i.val]? = some i := by
    have bound : i.val < (List.finRange n).length := by
      rw [List.length_finRange]
      exact i.isLt
    rw [List.getElem?_eq_getElem bound,List.getElem_finRange]
    exact congrArg some (Fin.ext rfl)
  have valid : target.val < (List.finRange n).length := by
    rw [List.length_finRange]
    exact target.isLt
  have result := capacityCellProduct_at (List.finRange n) (List.finRange n) source.val target.val valid
  simpa only [steinerAllArcQueries,List.length_finRange,get,Option.bind_some,Option.map_some] using result

/-- The exact low-first words in the intrinsic table, in dense row order. -/
def steinerForestIntrinsicCapacityCells {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (arrivals : List (Fin n × Fin n)) :
    List (List Bool) :=
  (steinerForestIntrinsicCapacityRows G h arrivals).map BinaryCapacityFlowRow.capacity

/-- A native row-major address reads the exact clipped intrinsic value at its pair of ranked keys. -/
theorem steinerForestIntrinsicCapacityCells_getElem?_value {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (arrivals : List (Fin n × Fin n)) (source target : SteinerIndexedForestVertex n h) :
    let size := steinerForestNetworkSize n h
    let labels := steinerForestNetworkIndex n h
    let scale := forestScale G h
    let charges := (forestFractionalRun G h arrivals).1
    ((steinerForestIntrinsicCapacityCells G h arrivals)[target.val+size*source.val]?).map binaryWordValue =
      some (min (steinerForestIntrinsicUnits G charges scale ((labels.prodCongr labels).symm (source,target))) scale) := by
  let size := steinerForestNetworkSize n h
  let address := target.val+size*source.val
  let all := steinerForestIntrinsicCapacityRows_values G h arrivals
  dsimp only at all
  have atAddress := congrArg (fun rows : List (_ × ℕ) => rows[address]?) all
  simp only [address,size,List.getElem?_map,steinerAllArcQueries_getElem?_rowMajor,Option.map_some] at atAddress
  have atValue := congrArg (Option.map Prod.snd) atAddress
  simpa only [steinerForestIntrinsicCapacityCells,List.getElem?_map,Option.map_some,Option.map_map,Function.comp_def]
    using atValue

/-- For a copied forest edge, that indexed binary cell stores the reference rounding units clipped at scale. -/
theorem steinerForestIntrinsicCapacityCells_copied {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (arrivals : List (Fin n × Fin n))
    (edge : HeightForestVertex (Fin n) h × HeightForestVertex (Fin n) h) :
    let size := steinerForestNetworkSize n h
    let labels := steinerForestNetworkIndex n h
    let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy edge)
    let scale := forestScale G h
    ((steinerForestIntrinsicCapacityCells G h arrivals)[key.2.val+size*key.1.val]?).map binaryWordValue =
      some (min (forestMetricUnits G (forestFractionalRun G h arrivals).1 scale edge) scale) := by
  let labels := steinerForestNetworkIndex n h
  let paired := labels.prodCongr labels
  let copied := forestNetworkCopy.prodMap forestNetworkCopy edge
  let key := paired copied
  let scale := forestScale G h
  let charges := (forestFractionalRun G h arrivals).1
  have atKey : ((steinerForestIntrinsicCapacityCells G h arrivals)[key.2.val+(steinerForestNetworkSize n h)*key.1.val]?).map
      binaryWordValue = some (min (steinerForestIntrinsicUnits G charges scale (paired.symm key)) scale) :=
    steinerForestIntrinsicCapacityCells_getElem?_value G h arrivals key.1 key.2
  have copyKey : paired.symm key = copied := paired.symm_apply_apply copied
  rw [copyKey] at atKey
  exact atKey.trans (congrArg (fun units => some (min units scale))
    (steinerForestIntrinsicUnits_copied G charges scale edge))

private abbrev OriginalCapacityCellsSymbol := SteinerWeightedRoundingContextSymbol
private abbrev OriginalCapacityCellsRaw := steinerUnaryForestOriginalCapacitiesMachine
private abbrev OriginalCapacityCellsExtract := steinerUnarySignedCapacityCellsMachine

/-- The final word is the original forest size followed by all its delimited capacity cells. -/
def steinerUnaryForestOriginalCapacityCellsAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List SteinerGraphSeedStartSymbol :=
  steinerUnarySignedCapacityCellsAnswer (steinerForestIntrinsicCapacityRows graph.toFinset h arrivals)

theorem steinerUnaryForestOriginalCapacityCellsAnswer_parts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals =
      (List.replicate (steinerForestNetworkSize n h) (some true)++
        none::encodeSteinerUnaryBitCells (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)).map
        steinerGraphSeedWordSymbol :=
  steinerUnarySignedCapacityCellsAnswer_parts _

private instance : Fintype OriginalCapacityCellsRaw.Λ := OriginalCapacityCellsRaw.ΛFin
private instance : Fintype OriginalCapacityCellsRaw.σ := OriginalCapacityCellsRaw.σFin
private instance : Fintype OriginalCapacityCellsExtract.Λ := OriginalCapacityCellsExtract.ΛFin
private instance : Fintype OriginalCapacityCellsExtract.σ := OriginalCapacityCellsExtract.σFin

private inductive OriginalCapacityCellsLabel where
  | raw (state : OriginalCapacityCellsRaw.Λ) | extract (state : OriginalCapacityCellsExtract.Λ) | finish
  deriving Fintype

private abbrev OriginalCapacityCellsRegister := OriginalCapacityCellsRaw.σ × OriginalCapacityCellsExtract.σ
private abbrev OriginalCapacityCellsCode :=
  StackMachineTag.Program (Fin 78) OriginalCapacityCellsSymbol OriginalCapacityCellsLabel OriginalCapacityCellsRegister
private abbrev OriginalCapacityCellsTapes := Fin 78 → List OriginalCapacityCellsSymbol

private def originalCapacityCellsInitial : OriginalCapacityCellsRegister :=
  (OriginalCapacityCellsRaw.initialState,OriginalCapacityCellsExtract.initialState)
private def originalCapacityCellsRawSlots : Fin 78 ↪ Fin 78 := Fin.castLEEmb (by decide)
private def originalCapacityCellsExtractSlots : Fin 2 ↪ Fin 78 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 78) 22).toEmbedding
private def originalCapacityCellsWire (word : SteinerGraphSeedStartSymbol) : OriginalCapacityCellsSymbol :=
  Sum.inr (Sum.inr word)

private def originalCapacityCellsRawTag : StackMachineTag OriginalCapacityCellsSymbol OriginalCapacityCellsSymbol
    OriginalCapacityCellsRaw.Λ OriginalCapacityCellsLabel OriginalCapacityCellsRaw.σ OriginalCapacityCellsRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .raw
  writeRegister s := (s,OriginalCapacityCellsExtract.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCapacityCellsExtractTag : StackMachineTag SteinerGraphSeedStartSymbol OriginalCapacityCellsSymbol
    OriginalCapacityCellsExtract.Λ OriginalCapacityCellsLabel OriginalCapacityCellsExtract.σ OriginalCapacityCellsRegister where
  writeSymbol := originalCapacityCellsWire
  readSymbol symbol := symbol.getRight?.bind Sum.getRight?
  writeLabel := .extract
  writeRegister s := (OriginalCapacityCellsRaw.initialState,s)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCapacityCellsProgram : OriginalCapacityCellsLabel → OriginalCapacityCellsCode
  | .raw state => StackIndexEmbedding.statement originalCapacityCellsRawSlots
    (originalCapacityCellsRawTag.returningStatement (.extract OriginalCapacityCellsExtract.main) (OriginalCapacityCellsRaw.m state))
  | .extract state => StackIndexEmbedding.statement originalCapacityCellsExtractSlots
    (originalCapacityCellsExtractTag.returningStatement .finish (OriginalCapacityCellsExtract.m state))
  | .finish => load (fun _ => originalCapacityCellsInitial) halt

/-- The signed result tape is used in place by the native capacity-cell adapter. -/
abbrev steinerUnaryForestOriginalCapacityCellsMachine : FinTM2 where
  K := Fin 78
  k₀ := 45
  k₁ := 22
  Γ _ := OriginalCapacityCellsSymbol
  Λ := OriginalCapacityCellsLabel
  σ := OriginalCapacityCellsRegister
  m := originalCapacityCellsProgram
  main := .raw OriginalCapacityCellsRaw.main
  initialState := originalCapacityCellsInitial

private def originalCapacityCellsEmpty : OriginalCapacityCellsTapes := fun _ => []
private def originalCapacityCellsTape (port : Fin 78) (word : List OriginalCapacityCellsSymbol) : OriginalCapacityCellsTapes :=
  Function.update originalCapacityCellsEmpty port word
private def originalCapacityCellsCfg (label : Option OriginalCapacityCellsLabel) (port : Fin 78) (word : List OriginalCapacityCellsSymbol) :
    steinerUnaryForestOriginalCapacityCellsMachine.Cfg := ⟨label,originalCapacityCellsInitial,originalCapacityCellsTape port word⟩
private abbrev OriginalCapacityCellsRun (a b : steinerUnaryForestOriginalCapacityCellsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalCapacityCellsMachine.step a (some b) clock
private def originalCapacityCellsThen {a b c : steinerUnaryForestOriginalCapacityCellsMachine.Cfg} {x y : ℕ}
    (first : OriginalCapacityCellsRun a b x) (second : OriginalCapacityCellsRun b c y) : OriginalCapacityCellsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def originalCapacityCellsInput {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :=
  encodeSteinerUnaryResidualGraph (steinerForestIntrinsicCapacityRows graph.toFinset h arrivals)

private theorem originalCapacityCellsInput_eq {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    (originalCapacityCellsInput h graph arrivals).map originalCapacityCellsWire =
      (steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals).map Sum.inr := by
  rw [steinerUnaryForestOriginalCapacitiesAnswer,List.map_map]
  rfl

private noncomputable def originalCapacityCellsRawRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    let out := (originalCapacityCellsInput h graph arrivals).map originalCapacityCellsWire
    OriginalCapacityCellsRun (originalCapacityCellsCfg (some (.raw OriginalCapacityCellsRaw.main)) 45 input)
      (originalCapacityCellsCfg (some (.extract OriginalCapacityCellsExtract.main)) 22 out)
      ((steinerUnaryForestOriginalCapacitiesClock h).eval input.length) := by
  let input := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let out := (steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let spare := originalCapacityCellsEmpty
  let next := OriginalCapacityCellsLabel.extract OriginalCapacityCellsExtract.main
  have vacant (slot : Fin 78) : spare (originalCapacityCellsRawSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton originalCapacityCellsRawSlots originalCapacityCellsRawTag next
    spare vacant rfl (initList OriginalCapacityCellsRaw input) 45 input (.raw OriginalCapacityCellsRaw.main)
    originalCapacityCellsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalCapacityCellsRawSlots originalCapacityCellsRawTag next
    spare vacant rfl (haltList OriginalCapacityCellsRaw out) 22 out next originalCapacityCellsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalCapacityCellsRawSlots originalCapacityCellsRawTag next spare
    (base := OriginalCapacityCellsRaw.m) (host := originalCapacityCellsProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalCapacitiesMachine_run h graph arrivals)
  rw [first,last] at run
  change OriginalCapacityCellsRun _ (originalCapacityCellsCfg _ 22 ((originalCapacityCellsInput h graph arrivals).map originalCapacityCellsWire)) _
  rw [originalCapacityCellsInput_eq]
  exact run

private noncomputable def originalCapacityCellsExtractRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let input := originalCapacityCellsInput h graph arrivals
    let out := steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals
    OriginalCapacityCellsRun (originalCapacityCellsCfg (some (.extract OriginalCapacityCellsExtract.main)) 22 (input.map originalCapacityCellsWire))
      (originalCapacityCellsCfg (some .finish) 22 (out.map originalCapacityCellsWire)) (2*input.length+2) := by
  let input := originalCapacityCellsInput h graph arrivals
  let out := steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals
  let spare := originalCapacityCellsEmpty
  have vacant (slot : Fin 2) : spare (originalCapacityCellsExtractSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalCapacityCellsExtractSlots originalCapacityCellsExtractTag .finish
    spare vacant (initList OriginalCapacityCellsExtract input) 0 input (.extract OriginalCapacityCellsExtract.main)
    originalCapacityCellsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalCapacityCellsExtractSlots originalCapacityCellsExtractTag .finish
    spare vacant (haltList OriginalCapacityCellsExtract out) 0 out .finish originalCapacityCellsInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalCapacityCellsExtract input (some out) (2*input.length+2) :=
    steinerUnarySignedCapacityCellsMachine_run (steinerForestIntrinsicCapacityRows graph.toFinset h arrivals)
  have run := StackIndexEmbedding.mountedReturn_run originalCapacityCellsExtractSlots originalCapacityCellsExtractTag .finish spare
    (base := OriginalCapacityCellsExtract.m) (host := originalCapacityCellsProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalCapacityCellsFinish (word : List OriginalCapacityCellsSymbol) :
    OriginalCapacityCellsRun (originalCapacityCellsCfg (some .finish) 22 word) (haltList steinerUnaryForestOriginalCapacityCellsMachine word) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (originalCapacityCellsCfg none 22 word) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none originalCapacityCellsInitial)
  funext slot
  by_cases here : slot = 22
  · subst slot; rfl
  · simp [originalCapacityCellsTape,originalCapacityCellsEmpty,here]

private theorem originalCapacityCellsInput_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    (originalCapacityCellsInput h graph arrivals).length ≤
      (steinerUnaryForestOriginalCapacitiesFrame h).eval (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length := by
  have shape := congrArg List.length (originalCapacityCellsInput_eq h graph arrivals)
  simp only [List.length_map] at shape
  rw [shape]
  exact steinerUnaryForestOriginalCapacitiesAnswer_length_le h graph arrivals

/-- The dense result shares the fixed-height polynomial width of the signed result. -/
theorem steinerUnaryForestOriginalCapacityCellsAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    (steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals).length ≤
      (steinerUnaryForestOriginalCapacitiesFrame h).eval (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length :=
  (steinerUnarySignedCapacityCellsAnswer_length_le _).trans (originalCapacityCellsInput_length_le h graph arrivals)

/-- Add one linear pass and order restoration to the original signed-capacity clock. -/
noncomputable def steinerUnaryForestOriginalCapacityCellsClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCapacitiesClock h+Polynomial.C 2*steinerUnaryForestOriginalCapacitiesFrame h+Polynomial.C 3

/-- Compute all exact binary capacity cells in one native execution from the original input. -/
noncomputable def steinerUnaryForestOriginalCapacityCellsMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    TM2OutputsInTime steinerUnaryForestOriginalCapacityCellsMachine raw
      (some ((steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals).map (Sum.inr ∘ Sum.inr)))
      ((steinerUnaryForestOriginalCapacityCellsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let out := (steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals).map originalCapacityCellsWire
  have run := originalCapacityCellsThen
    (originalCapacityCellsThen (originalCapacityCellsRawRun h graph arrivals) (originalCapacityCellsExtractRun h graph arrivals))
    (originalCapacityCellsFinish out)
  have initial : initList steinerUnaryForestOriginalCapacityCellsMachine raw =
      originalCapacityCellsCfg (some (.raw OriginalCapacityCellsRaw.main)) 45 raw := by
    apply congrArg (TM2.Cfg.mk (some (OriginalCapacityCellsLabel.raw OriginalCapacityCellsRaw.main)) originalCapacityCellsInitial)
    funext slot
    by_cases here : slot = 45
    · subst slot; rfl
    · simp [originalCapacityCellsTape,originalCapacityCellsEmpty,here]
  change EvalsToInTime _ (initList steinerUnaryForestOriginalCapacityCellsMachine raw) (some (haltList _ out)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have length : (originalCapacityCellsInput h graph arrivals).length ≤
      (steinerUnaryForestOriginalCapacitiesFrame h).eval raw.length :=
    originalCapacityCellsInput_length_le h graph arrivals
  change (steinerUnaryForestOriginalCapacitiesClock h).eval raw.length+(2*(originalCapacityCellsInput h graph arrivals).length+2)+1 ≤
    (steinerUnaryForestOriginalCapacityCellsClock h).eval raw.length
  simp only [steinerUnaryForestOriginalCapacityCellsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  omega

/-- The original input to the dense cell table has a uniform native polynomial at fixed height. -/
noncomputable def steinerUnaryForestOriginalCapacityCellsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) => encodeSteinerUnaryForestOriginalCapacities h input.2.1 input.2.2)
      id (fun input => (steinerUnaryForestOriginalCapacityCellsAnswer h input.2.1 input.2.2).map
        (Sum.inr ∘ Sum.inr : SteinerGraphSeedStartSymbol → OriginalCapacityCellsSymbol)) where
  tm := steinerUnaryForestOriginalCapacityCellsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalCapacityCellsClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalCapacityCellsMachine_run h input.2.1 input.2.2

end OnlineReachabilityPreservers
