import OnlineReachabilityPreservers.SteinerUnaryThinRawArcRows
import OnlineReachabilityPreservers.SteinerUnaryThinArcRowCount
import OnlineReachabilityPreservers.SteinerUnaryThinSeedPackets
import OnlineReachabilityPreservers.SteinerUnaryThinServiceOriginalGraphs

/-! Count the actual distinct canonical arcs and generate the matching fair-bit sample packets. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinCanonSeedCanon := steinerUnaryThinRawArcRowsMachine
private abbrev ThinCanonSeedCount := steinerUnaryThinArcRowCountMachine
private abbrev ThinCanonSeedPackets := steinerUnaryThinSeedPacketsMachine
private abbrev ThinCanonSeedPort := Fin 28
private abbrev ThinCanonSeedSymbol := SteinerThinSeedPacketSymbol
private abbrev ThinCanonSeedWord := List ThinCanonSeedSymbol
private abbrev ThinCanonSeedGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinCanonSeedInput := List SteinerSeedWordsSymbol

private instance : Fintype ThinCanonSeedCanon.Λ := ThinCanonSeedCanon.ΛFin
private instance : Fintype ThinCanonSeedCanon.σ := ThinCanonSeedCanon.σFin
private instance : Fintype ThinCanonSeedCount.Λ := ThinCanonSeedCount.ΛFin
private instance : Fintype ThinCanonSeedPackets.Λ := ThinCanonSeedPackets.ΛFin
private instance : Fintype ThinCanonSeedPackets.σ := ThinCanonSeedPackets.σFin

private inductive ThinCanonSeedLabel where
  | canonical (state : ThinCanonSeedCanon.Λ)
  | count (state : ThinCanonSeedCount.Λ)
  | packets (state : ThinCanonSeedPackets.Λ)
  | finish
  deriving Fintype

private abbrev ThinCanonSeedRegister := ThinCanonSeedCanon.σ × Option SteinerGraphSeedStartSymbol × ThinCanonSeedPackets.σ
private abbrev ThinCanonSeedCode :=
  StackMachineTag.Program ThinCanonSeedPort ThinCanonSeedSymbol ThinCanonSeedLabel ThinCanonSeedRegister

private def thinCanonSeedInitial : ThinCanonSeedRegister := (ThinCanonSeedCanon.initialState,none,ThinCanonSeedPackets.initialState)
private def thinCanonSeedCanonSlots : Fin 11 ↪ ThinCanonSeedPort := ⟨![27,24,1,2,3,4,5,6,7,8,9],by decide⟩
private def thinCanonSeedCountSlots : Fin 4 ↪ ThinCanonSeedPort := ⟨![24,26,14,0],by decide⟩
private def thinCanonSeedPacketSlots : Fin 26 ↪ ThinCanonSeedPort := Fin.castAddEmb 2
private def thinCanonSeedCountEntry : ThinCanonSeedLabel := .count ThinCanonSeedCount.main
private def thinCanonSeedPacketEntry : ThinCanonSeedLabel := .packets ThinCanonSeedPackets.main

private def thinCanonSeedCanonTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinCanonSeedSymbol ThinCanonSeedCanon.Λ ThinCanonSeedLabel
      ThinCanonSeedCanon.σ ThinCanonSeedRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (state,none,ThinCanonSeedPackets.initialState)
  readRegister := Prod.fst
  writeLabel := .canonical
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCanonSeedCountTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinCanonSeedSymbol ThinCanonSeedCount.Λ ThinCanonSeedLabel
      (Option SteinerGraphSeedStartSymbol) ThinCanonSeedRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinCanonSeedCanon.initialState,state,ThinCanonSeedPackets.initialState)
  readRegister := fun state => state.2.1
  writeLabel := .count
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCanonSeedPacketTag :
    StackMachineTag ThinCanonSeedSymbol ThinCanonSeedSymbol ThinCanonSeedPackets.Λ ThinCanonSeedLabel
      ThinCanonSeedPackets.σ ThinCanonSeedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (ThinCanonSeedCanon.initialState,none,state)
  readRegister := fun state => state.2.2
  writeLabel := .packets
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCanonSeedProgram : ThinCanonSeedLabel → ThinCanonSeedCode
  | .canonical state => StackIndexEmbedding.statement thinCanonSeedCanonSlots
      (thinCanonSeedCanonTag.returningStatement thinCanonSeedCountEntry (ThinCanonSeedCanon.m state))
  | .count state => StackIndexEmbedding.statement thinCanonSeedCountSlots
      (thinCanonSeedCountTag.returningStatement thinCanonSeedPacketEntry (ThinCanonSeedCount.m state))
  | .packets state => StackIndexEmbedding.statement thinCanonSeedPacketSlots
      (thinCanonSeedPacketTag.returningStatement .finish (ThinCanonSeedPackets.m state))
  | .finish => halt

/-- Prepare the canonical sample archive using only the raw graph and its raw seed. -/
abbrev steinerUnaryThinCanonicalSeedPacketsMachine : FinTM2 where
  K := ThinCanonSeedPort
  k₀ := 27
  k₁ := 25
  Γ _ := ThinCanonSeedSymbol
  Λ := ThinCanonSeedLabel
  σ := ThinCanonSeedRegister
  main := .canonical ThinCanonSeedCanon.main
  initialState := thinCanonSeedInitial
  m := thinCanonSeedProgram

private abbrev ThinCanonSeedHost := steinerUnaryThinCanonicalSeedPacketsMachine
private abbrev ThinCanonSeedRun (first last : ThinCanonSeedHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinCanonSeedHost.step first (some last) time

private def thinCanonSeedTapes (low : Fin 26 → ThinCanonSeedWord) (rev raw : ThinCanonSeedGraph)
    (port : ThinCanonSeedPort) : ThinCanonSeedWord :=
  Fin.addCases (m := 26) (n := 2) (motive := fun _ => ThinCanonSeedWord) low ![rev.map Sum.inl,raw.map Sum.inl] port

private def thinCanonSeedCfg (phase : Option ThinCanonSeedLabel) (low : Fin 26 → ThinCanonSeedWord)
    (rev raw : ThinCanonSeedGraph) : ThinCanonSeedHost.Cfg :=
  ⟨phase,thinCanonSeedInitial,thinCanonSeedTapes low rev raw⟩

private def thinCanonSeedAt (phase : Option ThinCanonSeedLabel) (m width : ℕ) (unread : ThinCanonSeedInput)
    (keys archive rev raw : ThinCanonSeedGraph) : ThinCanonSeedHost.Cfg :=
  thinCanonSeedCfg phase (steinerUnaryThinSeedPacketsHalted m width unread keys archive).stk rev raw

def steinerUnaryThinCanonicalSeedPacketsStart (raw : ThinCanonSeedGraph) (bits : List Bool)
    (archive : ThinCanonSeedGraph) : ThinCanonSeedHost.Cfg :=
  thinCanonSeedCfg (some ThinCanonSeedHost.main) (steinerUnaryThinSeedPacketsStart 0 bits [] archive).stk [] raw

def steinerUnaryThinCanonicalSeedPacketsHalted (raw rev : ThinCanonSeedGraph) (m width : ℕ)
    (unread : ThinCanonSeedInput) (keys archive : ThinCanonSeedGraph) : ThinCanonSeedHost.Cfg :=
  thinCanonSeedAt none m width unread keys archive rev raw

private def thinCanonSeedTally (m : ℕ) : ThinCanonSeedGraph :=
  List.replicate m (steinerGraphSeedWordSymbol (some true))

/-- The return frame includes the unchanged original graph and the reversed canonical arc word. -/
theorem steinerUnaryThinCanonicalSeedPacketsHalted_tapes (raw rev : ThinCanonSeedGraph) (m width : ℕ)
    (unread : ThinCanonSeedInput) (keys archive : ThinCanonSeedGraph) :
    (steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread keys archive).stk = fun port =>
      if port=14 then (thinCanonSeedTally m).map Sum.inl
      else if port=16 then unread.map steinerThinSeedPacketWordSymbol
      else if port=23 then (thinCanonSeedTally width).map Sum.inl
      else if port=24 then keys.map Sum.inl else if port=25 then archive.map Sum.inl
      else if port=26 then rev.map Sum.inl else if port=27 then raw.map Sum.inl else [] := by
  change thinCanonSeedTapes (steinerUnaryThinSeedPacketsHalted m width unread keys archive).stk rev raw = _
  rw [steinerUnaryThinSeedPacketsHalted_tapes]
  funext port
  fin_cases port <;> try rfl
  all_goals simp only [thinCanonSeedTally,List.map_replicate]
  all_goals rfl

private theorem thinCanonSeedPacketPlaced (low : Fin 26 → ThinCanonSeedWord) (rev raw : ThinCanonSeedGraph) :
    StackIndexEmbedding.tapesAt thinCanonSeedPacketSlots low (thinCanonSeedTapes (fun _ => []) rev raw) =
      thinCanonSeedTapes low rev raw := by
  funext port
  refine Fin.addCases (m := 26) (n := 2) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinCanonSeedPacketSlots low _ (thinCanonSeedPacketSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinCanonSeedTapes,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinCanonSeedTapes,Fin.addCases_right]
    · intro i same
      have values := congrArg (fun k : Fin 28 => k.val) same
      change i.val=26+j.val at values
      omega

private def thinCanonSeedPassive (bits : List Bool) (archive : ThinCanonSeedGraph) :
    ThinCanonSeedPort → ThinCanonSeedWord :=
  (steinerUnaryThinCanonicalSeedPacketsHalted [] [] 0 0 (bits.map (Sum.inr ∘ some)) [] archive).stk

private theorem thinCanonSeedCanonPlaced (raw keys archive : ThinCanonSeedGraph) (bits : List Bool) :
    StackIndexEmbedding.tapesAt thinCanonSeedCanonSlots ![raw.map Sum.inl,keys.map Sum.inl,[],[],[],[],[],[],[],[],[]]
      (thinCanonSeedPassive bits archive) =
      (steinerUnaryThinCanonicalSeedPacketsHalted raw [] 0 0 (bits.map (Sum.inr ∘ some)) keys archive).stk := by
  funext port
  by_cases live : ∃ i, thinCanonSeedCanonSlots i=port
  · obtain ⟨i,rfl⟩ := live
    rw [StackIndexEmbedding.tapesAt_image,steinerUnaryThinCanonicalSeedPacketsHalted_tapes]
    fin_cases i <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => live ⟨i,equal⟩)]
    have outsideKeys : port≠24 := fun same => live ⟨1,same.symm⟩
    have outsideRaw : port≠27 := fun same => live ⟨0,same.symm⟩
    simp only [thinCanonSeedPassive,steinerUnaryThinCanonicalSeedPacketsHalted_tapes,outsideKeys,outsideRaw,ite_false]

private theorem thinCanonSeedCountPlaced (raw keys reverse archive : ThinCanonSeedGraph) (bits : List Bool) (m : ℕ) :
    StackIndexEmbedding.tapesAt thinCanonSeedCountSlots ![keys.map Sum.inl,reverse.map Sum.inl,(thinCanonSeedTally m).map Sum.inl,[]]
      (steinerUnaryThinCanonicalSeedPacketsHalted raw [] 0 0 (bits.map (Sum.inr ∘ some)) [] archive).stk =
      (steinerUnaryThinCanonicalSeedPacketsHalted raw reverse m 0 (bits.map (Sum.inr ∘ some)) keys archive).stk := by
  funext port
  by_cases live : ∃ i, thinCanonSeedCountSlots i=port
  · obtain ⟨i,rfl⟩ := live
    rw [StackIndexEmbedding.tapesAt_image,steinerUnaryThinCanonicalSeedPacketsHalted_tapes]
    fin_cases i <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => live ⟨i,equal⟩)]
    have outsideKeys : port≠24 := fun same => live ⟨0,same.symm⟩
    have outsideReverse : port≠26 := fun same => live ⟨1,same.symm⟩
    have outsideCount : port≠14 := fun same => live ⟨2,same.symm⟩
    simp only [steinerUnaryThinCanonicalSeedPacketsHalted_tapes,outsideKeys,outsideReverse,outsideCount,ite_false]

private def thinCanonSeedThen {first middle last : ThinCanonSeedHost.Cfg} {x y : ℕ}
    (before : ThinCanonSeedRun first middle x) (after : ThinCanonSeedRun middle last y) : ThinCanonSeedRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinCanonSeedCanonicalize {n : ℕ} (graph : List (Fin n × Fin n)) (bits : List Bool)
    (archive : ThinCanonSeedGraph) :
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    ThinCanonSeedRun (steinerUnaryThinCanonicalSeedPacketsStart raw bits archive)
      (thinCanonSeedAt (some thinCanonSeedCountEntry) 0 0 (bits.map (Sum.inr ∘ some)) keys archive [] raw)
      (steinerUnaryThinRawArcRowsClock.eval raw.length) := by
  intro raw keys
  let before := steinerUnaryThinRawArcRowsStart raw
  let after := steinerUnaryThinRawArcRowsHalted raw keys
  let extra := thinCanonSeedPassive bits archive
  have run := StackIndexEmbedding.mountedReturn_run thinCanonSeedCanonSlots thinCanonSeedCanonTag
    thinCanonSeedCountEntry extra (base := ThinCanonSeedCanon.m) (host := thinCanonSeedProgram) (fun _ => rfl)
    (steinerUnaryThinRawArcRowsMachine_run graph)
  change ThinCanonSeedRun
    ⟨some ThinCanonSeedHost.main,thinCanonSeedInitial,StackIndexEmbedding.tapesAt thinCanonSeedCanonSlots
      (fun i => (before.stk i).map Sum.inl) extra⟩
    ⟨some thinCanonSeedCountEntry,thinCanonSeedInitial,StackIndexEmbedding.tapesAt thinCanonSeedCanonSlots
      (fun i => (after.stk i).map Sum.inl) extra⟩ _ at run
  have start : (fun i => (before.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinCanonSeedSymbol)) =
      ![raw.map Sum.inl,[],[],[],[],[],[],[],[],[],[]] := by funext i; fin_cases i <;> rfl
  have finish : (fun i => (after.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinCanonSeedSymbol)) =
      ![raw.map Sum.inl,keys.map Sum.inl,[],[],[],[],[],[],[],[],[]] := by funext i; fin_cases i <;> rfl
  rw [start,finish] at run
  rw [show StackIndexEmbedding.tapesAt thinCanonSeedCanonSlots ![raw.map Sum.inl,[],[],[],[],[],[],[],[],[],[]] extra = _
      from thinCanonSeedCanonPlaced raw [] archive bits,
    show StackIndexEmbedding.tapesAt thinCanonSeedCanonSlots ![raw.map Sum.inl,keys.map Sum.inl,[],[],[],[],[],[],[],[],[]] extra = _
      from thinCanonSeedCanonPlaced raw keys archive bits] at run
  rw [steinerUnaryThinRawArcRowsClock_eval]
  exact run

private noncomputable def thinCanonSeedCountRun {n : ℕ} (graph : List (Fin n × Fin n)) (bits : List Bool)
    (archive : ThinCanonSeedGraph) :
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    ThinCanonSeedRun
      (thinCanonSeedAt (some thinCanonSeedCountEntry) 0 0 (bits.map (Sum.inr ∘ some)) keys archive [] raw)
      (thinCanonSeedAt (some thinCanonSeedPacketEntry) graph.toFinset.card 0 (bits.map (Sum.inr ∘ some)) keys archive keys.reverse raw)
      (2*keys.length+2) := by
  intro raw keys
  let before := steinerUnaryThinArcRowCountStart keys
  let after := steinerUnaryThinArcRowCountHalted keys graph.toFinset.card
  let extra := (steinerUnaryThinCanonicalSeedPacketsHalted raw [] 0 0 (bits.map (Sum.inr ∘ some)) [] archive).stk
  have counted := steinerUnaryThinArcRowCountMachine_run (steinerPresentArcQueries graph.toFinset)
  simp only [steinerPresentArcQueries_length] at counted
  have run := StackIndexEmbedding.mountedReturn_run thinCanonSeedCountSlots thinCanonSeedCountTag thinCanonSeedPacketEntry extra
    (base := ThinCanonSeedCount.m) (host := thinCanonSeedProgram) (fun _ => rfl) counted
  change ThinCanonSeedRun
    ⟨some thinCanonSeedCountEntry,thinCanonSeedInitial,StackIndexEmbedding.tapesAt thinCanonSeedCountSlots
      (fun i => (before.stk i).map Sum.inl) extra⟩
    ⟨some thinCanonSeedPacketEntry,thinCanonSeedInitial,StackIndexEmbedding.tapesAt thinCanonSeedCountSlots
      (fun i => (after.stk i).map Sum.inl) extra⟩ (2*keys.length+2) at run
  have start : (fun i => (before.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinCanonSeedSymbol)) =
      ![keys.map Sum.inl,([] : ThinCanonSeedGraph).map Sum.inl,(thinCanonSeedTally 0).map Sum.inl,[]] := by
    funext i
    fin_cases i <;> rfl
  have finish : (fun i => (after.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinCanonSeedSymbol)) =
      ![keys.map Sum.inl,keys.reverse.map Sum.inl,(thinCanonSeedTally graph.toFinset.card).map Sum.inl,[]] := by
    funext i
    fin_cases i <;> rfl
  rw [start,finish] at run
  simp only [extra,thinCanonSeedCountPlaced] at run
  exact run

private noncomputable def thinCanonSeedPacketRun (m width : ℕ) (bits : List Bool) (unread : ThinCanonSeedInput)
    (keys archive remaining result rev raw : ThinCanonSeedGraph) (clock : ℕ)
    (child : EvalsToInTime ThinCanonSeedPackets.step (steinerUnaryThinSeedPacketsStart m bits keys archive)
      (some (steinerUnaryThinSeedPacketsHalted m width unread remaining result)) clock) :
    ThinCanonSeedRun (thinCanonSeedAt (some thinCanonSeedPacketEntry) m 0 (bits.map (Sum.inr ∘ some)) keys archive rev raw)
      (steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread remaining result) (clock+1) := by
  let before := steinerUnaryThinSeedPacketsStart m bits keys archive
  let after := steinerUnaryThinSeedPacketsHalted m width unread remaining result
  let extra := thinCanonSeedTapes (fun _ => []) rev raw
  have run := StackIndexEmbedding.mountedReturn_run thinCanonSeedPacketSlots thinCanonSeedPacketTag .finish extra
    (base := ThinCanonSeedPackets.m) (host := thinCanonSeedProgram) (fun _ => rfl) child
  change ThinCanonSeedRun
    ⟨some thinCanonSeedPacketEntry,thinCanonSeedInitial,StackIndexEmbedding.tapesAt thinCanonSeedPacketSlots
      (fun i => (before.stk i).map id) extra⟩
    ⟨some .finish,thinCanonSeedInitial,StackIndexEmbedding.tapesAt thinCanonSeedPacketSlots
      (fun i => (after.stk i).map id) extra⟩ clock at run
  simp only [extra,List.map_id,thinCanonSeedPacketPlaced] at run
  have done : ThinCanonSeedRun (thinCanonSeedAt (some .finish) m width unread remaining result rev raw)
      (steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread remaining result) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinCanonSeedThen run done

/-- Pair each distinct arc with its block in the canonical order used by the selector. -/
def steinerThinCanonicalSeedPacketInputs {n : ℕ} (G : Arcs (Fin n))
    (bits : G → Fin (thinModuloWidth G.card) → Bool) :
    List ((Fin n × Fin n) × (Fin (thinModuloWidth G.card) → Bool)) :=
  List.ofFn fun i : Fin G.card =>
    let arc := (steinerArcIndex G).symm i
    (arc.val,bits arc)

/-- The original fair-bit array is supplied as the concatenation of these fixed-width blocks. -/
def steinerThinCanonicalSeedBitStream {n : ℕ} (G : Arcs (Fin n))
    (bits : G → Fin (thinModuloWidth G.card) → Bool) : List Bool :=
  ((steinerThinCanonicalSeedPacketInputs G bits).map Prod.snd).flatMap List.ofFn

/-- Exactly one prescribed-width bit word is consumed for each original arc. -/
theorem steinerThinCanonicalSeedBitStream_length {n : ℕ} (G : Arcs (Fin n))
    (bits : G → Fin (thinModuloWidth G.card) → Bool) :
    (steinerThinCanonicalSeedBitStream G bits).length=G.card*thinModuloWidth G.card := by
  simp [steinerThinCanonicalSeedBitStream,steinerThinCanonicalSeedPacketInputs,List.length_flatMap,Function.comp_def]

theorem steinerThinCanonicalSeedPacketInputs_arcs {n : ℕ} (G : Arcs (Fin n))
    (bits : G → Fin (thinModuloWidth G.card) → Bool) :
    (steinerThinCanonicalSeedPacketInputs G bits).map Prod.fst = steinerPresentArcQueries G := by
  simp only [steinerThinCanonicalSeedPacketInputs,List.map_ofFn]
  symm
  apply List.ext_getElem
  · rw [steinerPresentArcQueries_length,List.length_ofFn]
  · intro i left right
    rw [List.getElem_ofFn]
    exact steinerPresentArcQueries_get G ⟨i,by simpa only [List.length_ofFn] using right⟩

theorem steinerThinCanonicalSeedPacketInputs_samples {n : ℕ} (G : Arcs (Fin n))
    (bits : G → Fin (thinModuloWidth G.card) → Bool) :
    steinerThinSeedPacketRows G.card (steinerThinCanonicalSeedPacketInputs G bits) =
      steinerUnaryThinServiceThresholdRows G (thinThresholdsFromFairBits G bits) := by
  simp only [steinerThinSeedPacketRows,steinerThinCanonicalSeedPacketInputs,List.map_ofFn,
    steinerUnaryThinServiceThresholdRows,steinerUnaryThinCacheCanonicalSamples,thinThresholdsFromFairBits,thinModuloThresholds]
  rfl

/-- Compute the selector's exact canonical fair-sample archive from the original graph and bit stream. -/
noncomputable def steinerUnaryThinCanonicalSeedPacketsMachine_rows {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : graph.toFinset → Fin (thinModuloWidth graph.toFinset.card) → Bool) (tail : List Bool)
    (archive : ThinCanonSeedGraph) :
    let G := graph.toFinset
    let m := G.card
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries G)
    let samples := steinerUnaryThinServiceThresholdRows G (thinThresholdsFromFairBits G bits)
    ThinCanonSeedRun (steinerUnaryThinCanonicalSeedPacketsStart raw (steinerThinCanonicalSeedBitStream G bits++tail) archive)
      (steinerUnaryThinCanonicalSeedPacketsHalted raw keys.reverse m (thinModuloWidth m)
        (Sum.inl false::tail.map (Sum.inr ∘ some)) [] ((encodeSteinerUnaryThinRoundingSampleStream samples).reverse++archive))
      (steinerUnaryThinRawArcRowsClock.eval raw.length+(2*keys.length+2)+(84*m^3+41*m^2+2*n*m+74*m+31)+1) := by
  intro G m raw keys samples
  let seed := steinerThinCanonicalSeedBitStream G bits++tail
  let input := steinerThinCanonicalSeedPacketInputs G bits
  let result := (encodeSteinerUnaryThinRoundingSampleStream samples).reverse++archive
  have first := thinCanonSeedCanonicalize graph seed archive
  have counted := thinCanonSeedCountRun graph seed archive
  have packets := steinerUnaryThinSeedPacketsMachine_rows m input tail archive (by
    simp only [input,steinerThinCanonicalSeedPacketInputs,List.length_ofFn,m])
  dsimp only at packets
  rw [show input.map Prod.fst=steinerPresentArcQueries G from steinerThinCanonicalSeedPacketInputs_arcs G bits,
    show steinerThinSeedPacketRows m input=samples from steinerThinCanonicalSeedPacketInputs_samples G bits] at packets
  have last := thinCanonSeedPacketRun m (thinModuloWidth m) seed (Sum.inl false::tail.map (Sum.inr ∘ some))
    keys archive [] result keys.reverse raw _ packets
  have run := thinCanonSeedThen (thinCanonSeedThen first counted) last
  simpa only [Nat.add_assoc] using run

/-- A short raw seed leaves the original and canonical graph tapes and the prior archive intact. -/
noncomputable def steinerUnaryThinCanonicalSeedPacketsMachine_short {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : List Bool) (archive : ThinCanonSeedGraph)
    (short : bits.length<graph.toFinset.card*thinModuloWidth graph.toFinset.card) :
    let m := graph.toFinset.card
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    ThinCanonSeedRun (steinerUnaryThinCanonicalSeedPacketsStart raw bits archive)
      (steinerUnaryThinCanonicalSeedPacketsHalted raw keys.reverse m (thinModuloWidth m) [] keys archive)
      (steinerUnaryThinRawArcRowsClock.eval raw.length+(2*keys.length+2)+(6*m^2+29*m+28)+1) := by
  intro m raw keys
  have first := thinCanonSeedCanonicalize graph bits archive
  have counted := thinCanonSeedCountRun graph bits archive
  have last := thinCanonSeedPacketRun m (thinModuloWidth m) bits [] keys archive keys archive keys.reverse raw _
    (steinerUnaryThinSeedPacketsMachine_short m bits keys archive short)
  have run := thinCanonSeedThen (thinCanonSeedThen first counted) last
  simpa only [Nat.add_assoc] using run

/-- A polynomial in the original graph encoding length, independent of unused input and past records. -/
noncomputable def steinerUnaryThinCanonicalSeedPacketsClock : Polynomial ℕ :=
  let X := Polynomial.X
  steinerUnaryThinRawArcRowsClock+Polynomial.C 88*X^3+Polynomial.C 43*X^2+Polynomial.C 74*X+Polynomial.C 34

/-- The complete native sample preparation has a polynomial clock in the original input length. -/
noncomputable def steinerUnaryThinCanonicalSeedPacketsMachine_polytime {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : graph.toFinset → Fin (thinModuloWidth graph.toFinset.card) → Bool) (tail : List Bool)
    (archive : ThinCanonSeedGraph) :
    let G := graph.toFinset
    let m := G.card
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries G)
    let samples := steinerUnaryThinServiceThresholdRows G (thinThresholdsFromFairBits G bits)
    ThinCanonSeedRun (steinerUnaryThinCanonicalSeedPacketsStart raw (steinerThinCanonicalSeedBitStream G bits++tail) archive)
      (steinerUnaryThinCanonicalSeedPacketsHalted raw keys.reverse m (thinModuloWidth m)
        (Sum.inl false::tail.map (Sum.inr ∘ some)) [] ((encodeSteinerUnaryThinRoundingSampleStream samples).reverse++archive))
      (steinerUnaryThinCanonicalSeedPacketsClock.eval raw.length) := by
  intro G m raw keys samples
  let X := raw.length
  have nLe : n≤X := by
    change n≤(steinerUnaryOriginalLateGraph graph).length
    rw [steinerUnaryOriginalLateGraph_dimension_and_rows,List.length_append]
    simp only [encodeSteinerUnaryAllVertexCandidates,List.length_replicate]
    omega
  have mLe : m≤X := (List.toFinset_card_le graph).trans (steinerUnaryThinServiceRawGraphCount_le graph)
  have keysLen : keys.length=(steinerUnaryCanonicalArcAnswer graph).length := by
    simp only [keys,G,encodeSteinerUnaryCutRowStream,steinerUnaryCanonicalArcAnswer,List.length_map]
  have keysBound : keys.length≤2*X^3 := by
    rw [keysLen]
    exact (steinerUnaryCanonicalArcAnswer_length_le graph).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nLe 3))
  have cube := Nat.pow_le_pow_left mLe 3
  have square := Nat.pow_le_pow_left mLe 2
  have product : n*m≤X^2 := by simpa only [pow_two] using Nat.mul_le_mul nLe mLe
  have productTwice : 2*n*m≤2*X^2 := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 product
  have run := steinerUnaryThinCanonicalSeedPacketsMachine_rows graph bits tail archive
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change steinerUnaryThinRawArcRowsClock.eval X+(2*keys.length+2)+(84*m^3+41*m^2+2*n*m+74*m+31)+1≤
    steinerUnaryThinCanonicalSeedPacketsClock.eval X
  simp only [steinerUnaryThinCanonicalSeedPacketsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
