import OnlineReachabilityPreservers.SteinerUnaryThinCanonicalSeedPackets
import OnlineReachabilityPreservers.SteinerUnaryThinScaledPacketPreparation
import OnlineReachabilityPreservers.SteinerUnaryThinServiceSimpleClock

/-! Generate and rescale the native threshold records from one original fair-bit stream. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinFairThresholdSeed := steinerUnaryThinCanonicalSeedPacketsMachine
private abbrev ThinFairThresholdScale := steinerUnaryThinScaledPacketPreparationMachine
private abbrev ThinFairThresholdPort := Fin 53
private abbrev ThinFairThresholdSymbol := SteinerThinSeedPacketSymbol
private abbrev ThinFairThresholdWord := List ThinFairThresholdSymbol
private abbrev ThinFairThresholdGraph := List SteinerGraphSeedStartSymbol

private instance : Fintype ThinFairThresholdSeed.Λ := ThinFairThresholdSeed.ΛFin
private instance : Fintype ThinFairThresholdSeed.σ := ThinFairThresholdSeed.σFin
private instance : Fintype ThinFairThresholdScale.Λ := ThinFairThresholdScale.ΛFin
private instance : Fintype ThinFairThresholdScale.σ := ThinFairThresholdScale.σFin

private inductive ThinFairThresholdLabel where
  | seed (state : ThinFairThresholdSeed.Λ)
  | inspect
  | scale (state : ThinFairThresholdScale.Λ)
  | finish
  deriving Fintype

private abbrev ThinFairThresholdRegister :=
  ThinFairThresholdSeed.σ × ThinFairThresholdScale.σ × Option ThinFairThresholdSymbol
private abbrev ThinFairThresholdCode := StackMachineTag.Program ThinFairThresholdPort ThinFairThresholdSymbol
  ThinFairThresholdLabel ThinFairThresholdRegister

private def thinFairThresholdInitial : ThinFairThresholdRegister :=
  (ThinFairThresholdSeed.initialState,ThinFairThresholdScale.initialState,none)

private def thinFairThresholdSeedSlots : Fin 28 ↪ ThinFairThresholdPort :=
  ⟨![26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,13,51,52],by decide⟩
private def thinFairThresholdScaleSlots : Fin 26 ↪ ThinFairThresholdPort := Fin.castAddEmb 27
private def thinFairThresholdScaleEntry : ThinFairThresholdLabel := .scale ThinFairThresholdScale.main

private def thinFairThresholdSeedTag :
    StackMachineTag ThinFairThresholdSymbol ThinFairThresholdSymbol ThinFairThresholdSeed.Λ ThinFairThresholdLabel
      ThinFairThresholdSeed.σ ThinFairThresholdRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,ThinFairThresholdScale.initialState,none)
  readRegister := Prod.fst
  writeLabel := .seed
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFairThresholdScaleTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinFairThresholdSymbol ThinFairThresholdScale.Λ ThinFairThresholdLabel
      ThinFairThresholdScale.σ ThinFairThresholdRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinFairThresholdSeed.initialState,state,none)
  readRegister := fun state => state.2.1
  writeLabel := .scale
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFairThresholdProgram : ThinFairThresholdLabel → ThinFairThresholdCode
  | .seed state => StackIndexEmbedding.statement thinFairThresholdSeedSlots
      (thinFairThresholdSeedTag.returningStatement .inspect (ThinFairThresholdSeed.m state))
  | .inspect => peek 42 (fun _ symbol => (ThinFairThresholdSeed.initialState,ThinFairThresholdScale.initialState,symbol)) <|
      branch (fun state => state.2.2.isSome)
        (load (fun _ => thinFairThresholdInitial) (goto (fun _ => thinFairThresholdScaleEntry)))
        (load (fun _ => thinFairThresholdInitial) halt)
  | .scale state => StackIndexEmbedding.statement thinFairThresholdScaleSlots
      (thinFairThresholdScaleTag.returningStatement .finish (ThinFairThresholdScale.m state))
  | .finish => halt

/-- Decode the raw fair seed into records, then rescale that live archive at the original cutoff. -/
abbrev steinerUnaryThinFairThresholdsMachine : FinTM2 where
  K := ThinFairThresholdPort
  k₀ := 52
  k₁ := 11
  Γ _ := ThinFairThresholdSymbol
  Λ := ThinFairThresholdLabel
  σ := ThinFairThresholdRegister
  main := .seed ThinFairThresholdSeed.main
  initialState := thinFairThresholdInitial
  m := thinFairThresholdProgram

private abbrev ThinFairThresholdHost := steinerUnaryThinFairThresholdsMachine
private abbrev ThinFairThresholdRun (first last : ThinFairThresholdHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinFairThresholdHost.step first (some last) time

private def thinFairThresholdHigh (port : Fin 27) : Fin 28 :=
  if port.val<25 then Fin.castSucc port else port.succ

private theorem thinFairThresholdHigh_slot (port : Fin 27) :
    thinFairThresholdSeedSlots (thinFairThresholdHigh port)=Fin.natAdd 26 port := by
  fin_cases port <;> rfl

private theorem thinFairThresholdOther_seed_slot (port : Fin 28) (different : port≠25) :
    26≤(thinFairThresholdSeedSlots port).val := by
  fin_cases port <;> first | decide | exact False.elim (different rfl)

private def thinFairThresholdTapes (scale : Fin 26 → ThinFairThresholdGraph) (seed : Fin 28 → ThinFairThresholdWord)
    (port : ThinFairThresholdPort) : ThinFairThresholdWord :=
  Fin.addCases (m := 26) (n := 27) (motive := fun _ => ThinFairThresholdWord)
    (fun i => (scale i).map Sum.inl) (fun j => seed (thinFairThresholdHigh j)) port

private def thinFairThresholdCfg (phase : Option ThinFairThresholdLabel) (scaled : ThinFairThresholdScale.Cfg)
    (seed : ThinFairThresholdSeed.Cfg) : ThinFairThresholdHost.Cfg :=
  ⟨phase,thinFairThresholdInitial,thinFairThresholdTapes scaled.stk seed.stk⟩

def steinerUnaryThinFairThresholdsStart (raw : ThinFairThresholdGraph) (bits cutoff : List Bool) (n : ℕ)
    (archive : ThinFairThresholdGraph) : ThinFairThresholdHost.Cfg :=
  thinFairThresholdCfg (some ThinFairThresholdHost.main)
    (steinerUnaryThinScaledPacketPreparationStart cutoff n [] archive) (steinerUnaryThinCanonicalSeedPacketsStart raw bits [])

def steinerUnaryThinFairThresholdsHalted (scaled : ThinFairThresholdScale.Cfg) (seed : ThinFairThresholdSeed.Cfg) :
    ThinFairThresholdHost.Cfg := thinFairThresholdCfg none scaled seed

private theorem thinFairThresholdSeedMounted (old live : Fin 26 → ThinFairThresholdGraph)
    (seed : Fin 28 → ThinFairThresholdWord) (packet : seed 25=(live 13).map Sum.inl)
    (unchanged : ∀ i, i≠13 → old i=live i) :
    StackIndexEmbedding.tapesAt thinFairThresholdSeedSlots seed (thinFairThresholdTapes old (fun _ => [])) =
      thinFairThresholdTapes live seed := by
  funext port
  refine Fin.addCases (m := 26) (n := 27) ?_ ?_ port
  · intro i
    by_cases shared : i=13
    · subst i
      change StackIndexEmbedding.tapesAt thinFairThresholdSeedSlots _ _ (thinFairThresholdSeedSlots 25)=_
      rw [StackIndexEmbedding.tapesAt_image]
      exact packet
    · rw [StackIndexEmbedding.tapesAt_extra]
      · simp only [thinFairThresholdTapes,Fin.addCases_left,unchanged i shared]
      · intro j same
        by_cases together : j=25
        · subst j
          exact shared (Fin.ext (congrArg (fun k : Fin 53 => k.val) same).symm)
        · have lower := thinFairThresholdOther_seed_slot j together
          have value := congrArg (fun k : Fin 53 => k.val) same
          change (thinFairThresholdSeedSlots j).val=i.val at value
          omega
  · intro j
    rw [← thinFairThresholdHigh_slot j,StackIndexEmbedding.tapesAt_image,thinFairThresholdHigh_slot]
    simp only [thinFairThresholdTapes,Fin.addCases_right]

private theorem thinFairThresholdScaleMounted (low : Fin 26 → ThinFairThresholdGraph)
    (seed : Fin 28 → ThinFairThresholdWord) :
    StackIndexEmbedding.tapesAt thinFairThresholdScaleSlots (fun i => (low i).map Sum.inl)
      (thinFairThresholdTapes (fun _ => []) seed) = thinFairThresholdTapes low seed := by
  funext port
  refine Fin.addCases (m := 26) (n := 27) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinFairThresholdScaleSlots _ _ (thinFairThresholdScaleSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinFairThresholdTapes,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinFairThresholdTapes,Fin.addCases_right]
    · intro i same
      have value := congrArg (fun k : Fin 53 => k.val) same
      change i.val=26+j.val at value
      omega

private def thinFairThresholdThen {first middle last : ThinFairThresholdHost.Cfg} {x y : ℕ}
    (before : ThinFairThresholdRun first middle x) (after : ThinFairThresholdRun middle last y) :
    ThinFairThresholdRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinFairThresholdSeedRun (raw rev : ThinFairThresholdGraph) (bits cutoff : List Bool)
    (n m width : ℕ) (unread : List SteinerSeedWordsSymbol) (keys stored archive : ThinFairThresholdGraph) (clock : ℕ)
    (child : EvalsToInTime ThinFairThresholdSeed.step (steinerUnaryThinCanonicalSeedPacketsStart raw bits [])
      (some (steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread keys stored)) clock) :
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread keys stored
    ThinFairThresholdRun (steinerUnaryThinFairThresholdsStart raw bits cutoff n archive)
      (thinFairThresholdCfg (some .inspect) (steinerUnaryThinScaledPacketPreparationStart cutoff n stored archive) seed) clock := by
  intro seed
  let initial := steinerUnaryThinCanonicalSeedPacketsStart raw bits []
  let old := steinerUnaryThinScaledPacketPreparationStart cutoff n [] archive
  let live := steinerUnaryThinScaledPacketPreparationStart cutoff n stored archive
  let extra := thinFairThresholdTapes old.stk (fun _ => [])
  have run := StackIndexEmbedding.mountedReturn_run thinFairThresholdSeedSlots thinFairThresholdSeedTag .inspect extra
    (base := ThinFairThresholdSeed.m) (host := thinFairThresholdProgram) (fun _ => rfl) child
  change ThinFairThresholdRun
    ⟨some ThinFairThresholdHost.main,thinFairThresholdInitial,StackIndexEmbedding.tapesAt thinFairThresholdSeedSlots
      (fun i => (initial.stk i).map id) extra⟩
    ⟨some .inspect,thinFairThresholdInitial,StackIndexEmbedding.tapesAt thinFairThresholdSeedSlots
      (fun i => (seed.stk i).map id) extra⟩ clock at run
  simp only [List.map_id] at run
  have before : initial.stk 25=(old.stk 13).map Sum.inl := rfl
  have after : seed.stk 25=(live.stk 13).map Sum.inl := rfl
  have keeps (i : Fin 26) (different : i≠13) : old.stk i=live.stk i := by
    unfold old live
    rw [steinerUnaryThinScaledPacketPreparationStart_tapes,steinerUnaryThinScaledPacketPreparationStart_tapes]
    simp only [different,ite_false]
  rw [show StackIndexEmbedding.tapesAt thinFairThresholdSeedSlots initial.stk extra = _ from
      thinFairThresholdSeedMounted old.stk old.stk initial.stk before (fun _ _ => rfl),
    show StackIndexEmbedding.tapesAt thinFairThresholdSeedSlots seed.stk extra = _ from
      thinFairThresholdSeedMounted old.stk live.stk seed.stk after keeps] at run
  exact run

private def thinFairThresholdInspect (raw rev : ThinFairThresholdGraph) (cutoff : List Bool) (n m width : ℕ)
    (head : SteinerSeedWordsSymbol) (tail : List SteinerSeedWordsSymbol) (keys stored archive : ThinFairThresholdGraph) :
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width (head::tail) keys stored
    let scale := steinerUnaryThinScaledPacketPreparationStart cutoff n stored archive
    ThinFairThresholdRun (thinFairThresholdCfg (some .inspect) scale seed)
      (thinFairThresholdCfg (some thinFairThresholdScaleEntry) scale seed) 1 := ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def thinFairThresholdScaleRun (cutoff : List Bool) (n A B : ℕ) (stored old archive : ThinFairThresholdGraph)
    (seed : ThinFairThresholdSeed.Cfg) (clock : ℕ)
    (child : EvalsToInTime ThinFairThresholdScale.step (steinerUnaryThinScaledPacketPreparationStart cutoff n stored old)
      (some (steinerUnaryThinScaledPacketPreparationHalted cutoff n A B archive)) clock) :
    let first := steinerUnaryThinScaledPacketPreparationStart cutoff n stored old
    let last := steinerUnaryThinScaledPacketPreparationHalted cutoff n A B archive
    ThinFairThresholdRun (thinFairThresholdCfg (some thinFairThresholdScaleEntry) first seed)
      (steinerUnaryThinFairThresholdsHalted last seed) (clock+1) := by
  intro first last
  let extra := thinFairThresholdTapes (fun _ => []) seed.stk
  have run := StackIndexEmbedding.mountedReturn_run thinFairThresholdScaleSlots thinFairThresholdScaleTag .finish extra
    (base := ThinFairThresholdScale.m) (host := thinFairThresholdProgram) (fun _ => rfl) child
  change ThinFairThresholdRun
    ⟨some thinFairThresholdScaleEntry,thinFairThresholdInitial,StackIndexEmbedding.tapesAt thinFairThresholdScaleSlots
      (fun i => (first.stk i).map Sum.inl) extra⟩
    ⟨some .finish,thinFairThresholdInitial,StackIndexEmbedding.tapesAt thinFairThresholdScaleSlots
      (fun i => (last.stk i).map Sum.inl) extra⟩ _ at run
  simp only [extra,thinFairThresholdScaleMounted] at run
  have done : ThinFairThresholdRun (thinFairThresholdCfg (some .finish) last seed)
      (steinerUnaryThinFairThresholdsHalted last seed) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinFairThresholdThen run done

theorem steinerUnaryThinFairThresholdsHalted_scale_tape (scaled : ThinFairThresholdScale.Cfg)
    (seed : ThinFairThresholdSeed.Cfg) (i : Fin 26) :
    (steinerUnaryThinFairThresholdsHalted scaled seed).stk (Fin.castAdd 27 i)=(scaled.stk i).map Sum.inl := by
  simp only [steinerUnaryThinFairThresholdsHalted,thinFairThresholdCfg,thinFairThresholdTapes,Fin.addCases_left]

theorem steinerUnaryThinFairThresholdsHalted_graph_tape (scaled : ThinFairThresholdScale.Cfg)
    (raw rev : ThinFairThresholdGraph) (m width : ℕ) (unread : List SteinerSeedWordsSymbol)
    (keys stored : ThinFairThresholdGraph) :
    (steinerUnaryThinFairThresholdsHalted scaled
      (steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread keys stored)).stk 52=raw.map Sum.inl := rfl

theorem steinerUnaryThinFairThresholdsHalted_seed_tape (scaled : ThinFairThresholdScale.Cfg)
    (raw rev : ThinFairThresholdGraph) (m width : ℕ) (unread : List SteinerSeedWordsSymbol)
    (keys stored : ThinFairThresholdGraph) :
    (steinerUnaryThinFairThresholdsHalted scaled
      (steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread keys stored)).stk 42=
        unread.map steinerThinSeedPacketWordSymbol := rfl

private theorem thinFairThresholdFields {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (row : BinaryThinThresholdRow n) (present : row∈steinerUnaryThinServiceThresholdRows G sample) :
    row.sample.length≤G.card ∧ binaryWordValue row.sample≤G.card := by
  simp only [steinerUnaryThinServiceThresholdRows,steinerUnaryThinCacheCanonicalSamples] at present
  obtain ⟨index,rfl⟩ := List.mem_ofFn.mp present
  let rank := sample ((steinerArcIndex G).symm index)
  change rank.val.bits.length≤G.card ∧ binaryWordValue rank.val.bits≤G.card
  rw [Nat.size_eq_bits_len,steinerUnaryBinaryWord_value]
  exact ⟨(Nat.size_le.mpr Nat.lt_two_pow_self).trans rank.isLt.le,rank.isLt.le⟩

private def thinFairThresholdScaleBound (n m cutoffWidth : ℕ) : ℕ :=
  (2*n+7)*cutoffWidth+2*n^2+139*n+132+m*(4*n+15*m+13*((5*n+4)*m)+12*(5*n+4)+37)

/-- Compute the exact dimension-admission sample archive from the original graph and fair bits. -/
noncomputable def steinerUnaryThinFairThresholdsMachine_sampled {n : ℕ} (graph : List (Fin n × Fin n))
    (cutoff : List Bool) (fair : graph.toFinset → Fin (thinModuloWidth graph.toFinset.card) → Bool)
    (suffix : List Bool) (archive : ThinFairThresholdGraph) :
    let G := graph.toFinset
    let m := G.card
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries G)
    let sample := thinThresholdsFromFairBits G fair
    let rows := steinerUnaryThinServiceThresholdRows G sample
    let A := thinRoundingFactor n (min n (binaryWordValue cutoff))
    let B := thinRoundingFactor n n
    let word := encodeSteinerUnaryThinRoundingSampleStream rows
    let scaledWord := encodeSteinerUnaryThinRoundingSampleStream
      (steinerUnaryThinServiceSimpleThresholdRows G (binaryWordValue cutoff) sample)
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw keys.reverse m (thinModuloWidth m)
      (Sum.inl false::suffix.map (Sum.inr ∘ some)) [] word.reverse
    let scale := steinerUnaryThinScaledPacketPreparationHalted cutoff n A B (scaledWord.reverse++archive)
    ThinFairThresholdRun (steinerUnaryThinFairThresholdsStart raw (steinerThinCanonicalSeedBitStream G fair++suffix) cutoff n archive)
      (steinerUnaryThinFairThresholdsHalted scale seed)
      (steinerUnaryThinCanonicalSeedPacketsClock.eval raw.length+thinFairThresholdScaleBound n m cutoff.length+2) := by
  intro G m raw keys sample rows A B word scaledWord seed scale
  let bits := steinerThinCanonicalSeedBitStream G fair++suffix
  let unread : List SteinerSeedWordsSymbol := suffix.map (Sum.inr ∘ some)
  have generated := steinerUnaryThinCanonicalSeedPacketsMachine_polytime graph fair suffix []
  dsimp only at generated
  rw [List.append_nil] at generated
  have prepare := thinFairThresholdSeedRun raw keys.reverse bits cutoff n m (thinModuloWidth m)
    (Sum.inl false::unread) [] word.reverse archive _ generated
  have inspect := thinFairThresholdInspect raw keys.reverse cutoff n m (thinModuloWidth m) (Sum.inl false) unread []
    word.reverse archive
  have factors : B≤5*n+4 := by
    have log := Nat.log2_le_self n
    change n+4*(n.log2+1)≤5*n+4
    omega
  have digits (row : BinaryThinThresholdRow n) (present : row∈rows) : row.sample.length≤m :=
    (thinFairThresholdFields G sample row present).1
  have ranks (row : BinaryThinThresholdRow n) (present : row∈rows) : binaryWordValue row.sample≤m :=
    (thinFairThresholdFields G sample row present).2
  have rescale := steinerUnaryThinScaledPacketPreparationMachine_run rows cutoff m m (5*n+4) archive digits ranks factors
  have run := thinFairThresholdThen (thinFairThresholdThen prepare inspect)
    (thinFairThresholdScaleRun cutoff n A B word.reverse archive (scaledWord.reverse++archive) seed _ rescale)
  have count : rows.length=m := by
    simp only [rows,m,steinerUnaryThinServiceThresholdRows,steinerUnaryThinCacheCanonicalSamples,List.length_ofFn]
  have packed : word.length≤m*(2*n+m+1) := by
    simpa only [count,Nat.add_assoc] using encodeSteinerUnaryThinRoundingSampleStream_length_le rows m digits
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  dsimp only [thinFairThresholdScaleBound]
  change (steinerUnaryThinCanonicalSeedPacketsClock.eval raw.length+1)+
    (((2*n+7)*cutoff.length+2*n^2+139*n+132+word.length+
      rows.length*(2*n+6*m+13*((5*n+4)*m)+8*m+12*(5*n+4)+36))+1)≤_
  rw [count]
  calc
    _ ≤ (steinerUnaryThinCanonicalSeedPacketsClock.eval raw.length+1)+
      (((2*n+7)*cutoff.length+2*n^2+139*n+132+m*(2*n+m+1)+
        m*(2*n+6*m+13*((5*n+4)*m)+8*m+12*(5*n+4)+36))+1) := by omega
    _ = _ := by ring

/-- Insufficient seed bits halt before scaling, preserving the cutoff and any previous output archive. -/
noncomputable def steinerUnaryThinFairThresholdsMachine_short {n : ℕ} (graph : List (Fin n × Fin n))
    (cutoff bits : List Bool) (archive : ThinFairThresholdGraph)
    (short : bits.length<graph.toFinset.card*thinModuloWidth graph.toFinset.card) :
    let m := graph.toFinset.card
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw keys.reverse m (thinModuloWidth m) [] keys []
    ThinFairThresholdRun (steinerUnaryThinFairThresholdsStart raw bits cutoff n archive)
      (steinerUnaryThinFairThresholdsHalted (steinerUnaryThinScaledPacketPreparationStart cutoff n [] archive) seed)
      (steinerUnaryThinRawArcRowsClock.eval raw.length+(2*keys.length+2)+(6*m^2+29*m+28)+2) := by
  intro m raw keys seed
  let scale := steinerUnaryThinScaledPacketPreparationStart cutoff n [] archive
  have packet := steinerUnaryThinCanonicalSeedPacketsMachine_short graph bits [] short
  have assemble := thinFairThresholdSeedRun raw keys.reverse bits cutoff n m (thinModuloWidth m) [] keys [] archive _ packet
  have stop : ThinFairThresholdRun (thinFairThresholdCfg (some .inspect) scale seed)
    (steinerUnaryThinFairThresholdsHalted scale seed) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinFairThresholdThen assemble stop
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  dsimp only [raw,keys,m]
  omega

/-- Both generating and rescaling the samples have a polynomial clock in the original input length. -/
noncomputable def steinerUnaryThinFairThresholdsClock : Polynomial ℕ :=
  let X := Polynomial.X
  steinerUnaryThinCanonicalSeedPacketsClock+65*X^3+135*X^2+231*X+134

theorem steinerUnaryThinFairThresholdsClock_le {n : ℕ} (graph requests : List (Fin n × Fin n)) (cutoff : List Bool) :
    let raw := steinerUnaryOriginalLateGraph graph
    let X := steinerUnaryThinServiceSimpleSourceLength graph requests cutoff
    steinerUnaryThinCanonicalSeedPacketsClock.eval raw.length+
      thinFairThresholdScaleBound n graph.toFinset.card cutoff.length+2≤steinerUnaryThinFairThresholdsClock.eval X := by
  intro raw X
  let m := graph.toFinset.card
  have rawLe : raw.length≤X := by
    dsimp only [X,raw,steinerUnaryThinServiceSimpleSourceLength]
    omega
  have mLe : m≤X := ((List.toFinset_card_le graph).trans (steinerUnaryThinServiceRawGraphCount_le graph)).trans rawLe
  have nLe : n≤X := by
    dsimp only [X,steinerUnaryThinServiceSimpleSourceLength]
    omega
  have cutoffLe : cutoff.length≤X := by
    dsimp only [X,steinerUnaryThinServiceSimpleSourceLength]
    omega
  have monotone : Monotone steinerUnaryThinCanonicalSeedPacketsClock.eval := by
    intro a b below
    change steinerUnaryThinCanonicalSeedPacketsClock.eval a≤steinerUnaryThinCanonicalSeedPacketsClock.eval b
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _))
  have prepBound : thinFairThresholdScaleBound n m cutoff.length≤thinFairThresholdScaleBound X X X := by
    unfold thinFairThresholdScaleBound
    gcongr
  calc
    _ ≤ steinerUnaryThinCanonicalSeedPacketsClock.eval X+thinFairThresholdScaleBound X X X+2 :=
      Nat.add_le_add_right (Nat.add_le_add (monotone rawLe) prepBound) 2
    _ = _ := by
      simp only [steinerUnaryThinFairThresholdsClock,thinFairThresholdScaleBound,Polynomial.eval_add,
        Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
      ring

end OnlineReachabilityPreservers
