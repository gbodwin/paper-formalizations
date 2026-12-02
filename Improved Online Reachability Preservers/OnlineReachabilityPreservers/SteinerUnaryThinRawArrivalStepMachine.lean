import OnlineReachabilityPreservers.SteinerUnaryThinAdmissionHistoryStepMachine
import OnlineReachabilityPreservers.SteinerUnaryThinRequestEncodingMachine

/-! One native arrival word supplies both admission queries and the history update. -/

namespace OnlineReachabilityPreservers

open Turing TM2 FinTM2 StateTransition Turing.TM2.Stmt

private abbrev RawThinEncode := steinerUnaryThinRequestEncodingMachine
private abbrev RawThinAdmit := steinerUnaryThinAdmissionHistoryStepMachine
private abbrev RawThinSymbol := SteinerThinAdmissionSymbol
private abbrev RawThinWord := List RawThinSymbol
private abbrev RawThinGraphWord := List SteinerGraphSeedStartSymbol
private abbrev RawThinEndpointWord := List SteinerForestScheduledLegEndpointSymbol
private abbrev RawThinPorts := Fin (78+2)

private instance : Fintype RawThinEncode.Λ := RawThinEncode.ΛFin
private instance : Fintype RawThinAdmit.Λ := RawThinAdmit.ΛFin
private instance : Fintype RawThinEncode.σ := RawThinEncode.σFin
private instance : Fintype RawThinAdmit.σ := RawThinAdmit.σFin
private instance : Fintype RawThinSymbol := RawThinAdmit.Γk₀Fin

private inductive RawThinLabel where
  | encode (stage : RawThinEncode.Λ)
  | admit (stage : RawThinAdmit.Λ)
  | finish
  deriving Fintype

private abbrev RawThinRegister := RawThinEncode.σ × RawThinAdmit.σ
private abbrev RawThinProgram := StackMachineTag.Program RawThinPorts RawThinSymbol RawThinLabel RawThinRegister

private def rawThinEncodeSlots : Fin 4 ↪ RawThinPorts := ⟨![72,78,79,63],by decide⟩
private def rawThinAdmitSlots : Fin 78 ↪ RawThinPorts := Fin.castAddEmb 2
private def rawThinAdmitEntry : RawThinLabel := .admit RawThinAdmit.main

private def rawThinEncodeTag :
    StackMachineTag RawThinSymbol RawThinSymbol RawThinEncode.Λ RawThinLabel RawThinEncode.σ RawThinRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun reg => (reg,RawThinAdmit.initialState)
  readRegister := Prod.fst
  writeLabel := .encode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawThinAdmitTag :
    StackMachineTag RawThinSymbol RawThinSymbol RawThinAdmit.Λ RawThinLabel RawThinAdmit.σ RawThinRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun reg => (RawThinEncode.initialState,reg)
  readRegister := Prod.snd
  writeLabel := .admit
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawThinProgram : RawThinLabel → RawThinProgram
  | .encode stage => StackIndexEmbedding.statement rawThinEncodeSlots
      (rawThinEncodeTag.returningStatement rawThinAdmitEntry (RawThinEncode.m stage))
  | .admit stage => StackIndexEmbedding.statement rawThinAdmitSlots
      (rawThinAdmitTag.returningStatement .finish (RawThinAdmit.m stage))
  | .finish => halt

/-- Encode the original arrival directly on the reachability query tape.
The admission worker reads the same original row for novelty and history. -/
abbrev steinerUnaryThinRawArrivalStepMachine : FinTM2 where
  K := RawThinPorts
  k₀ := 72
  k₁ := 73
  Γ _ := RawThinSymbol
  Λ := RawThinLabel
  σ := RawThinRegister
  main := .encode RawThinEncode.main
  initialState := (RawThinEncode.initialState,RawThinAdmit.initialState)
  m := rawThinProgram

private abbrev RawThinHost := steinerUnaryThinRawArrivalStepMachine
private abbrev RawThinRun (first last : RawThinHost.Cfg) (steps : ℕ) :=
  EvalsToInTime RawThinHost.step first (some last) steps

private def rawThinTapes (low : Fin 78 → RawThinWord) : RawThinPorts → RawThinWord :=
  Fin.addCases (m := 78) (n := 2) (motive := fun _ => RawThinWord) low (fun _ => [])

private def rawThinAdmitCfg (label : Option RawThinLabel) (state : RawThinAdmit.Cfg) : RawThinHost.Cfg :=
  ⟨label,(RawThinEncode.initialState,state.var),rawThinTapes state.stk⟩

/-- The request field starts empty. Only the original next-arrival encoding
is supplied, alongside the cached graph and vertex probes and earlier history. -/
def steinerUnaryThinRawArrivalStepStart (graph probes : RawThinGraphWord) (bits : List Bool)
    (cap : ℕ) (carry : RawThinGraphWord) (candidate seen suffix : RawThinEndpointWord) : RawThinHost.Cfg :=
  let base := steinerUnaryThinAdmissionHistoryStepStart ![graph,[],probes,[]] bits cap carry candidate seen suffix
  ⟨some RawThinHost.main,RawThinHost.initialState,rawThinTapes base.stk⟩

private theorem rawThinAdmitMount (low : Fin 78 → RawThinWord) :
    StackIndexEmbedding.tapesAt rawThinAdmitSlots low (fun _ => []) = rawThinTapes low := by
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    change (StackIndexEmbedding.tapesAt rawThinAdmitSlots low _) (rawThinAdmitSlots i) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp [rawThinTapes]
  · intro i
    have outside (j : Fin 78) : rawThinAdmitSlots j ≠ Fin.natAdd 78 i := by
      intro same
      have values := congrArg Fin.val same
      change j.val = 78+i.val at values
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [rawThinTapes,Fin.addCases_right]

private theorem rawThinAdmitMounted (state : RawThinAdmit.Cfg) (phase : RawThinLabel)
    (label : (rawThinAdmitTag.returningConfiguration .finish state).l=some phase) :
    StackIndexEmbedding.mountedReturn rawThinAdmitSlots rawThinAdmitTag .finish (fun _ => []) state =
      rawThinAdmitCfg (some phase) state := by
  change (⟨(rawThinAdmitTag.returningConfiguration .finish state).l,
      (RawThinEncode.initialState,state.var),
      StackIndexEmbedding.tapesAt rawThinAdmitSlots (fun i => (state.stk i).map id) (fun _ => [])⟩
      : RawThinHost.Cfg) = _
  simp only [List.map_id,label,rawThinAdmitMount]
  rfl

private theorem rawThinExtendLowUpdate {m n : ℕ} {A : Type*} (f : Fin m → A) (g : Fin n → A)
    (port : Fin m) (word : A) :
    Fin.addCases (motive := fun _ => A) (Function.update f port word) g =
      Function.update (Fin.addCases (motive := fun _ => A) f g) (Fin.castAdd n port) word := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.addCases_left]
    by_cases same : j = port
    · subst j
      rw [Function.update_self,Function.update_self]
    · have distinct : Fin.castAdd n j ≠ Fin.castAdd n port :=
        fun eq => same (Fin.ext (congrArg (@Fin.val (m+n)) eq))
      rw [Function.update_of_ne same,Function.update_of_ne distinct,Fin.addCases_left]
  · intro j
    rw [Fin.addCases_right]
    have distinct : Fin.natAdd m j ≠ Fin.castAdd n port := by
      intro eq
      have values := congrArg Fin.val eq
      change m+j.val=port.val at values
      omega
    rw [Function.update_of_ne distinct,Fin.addCases_right]

private theorem rawThinExtendHighUpdate {m n : ℕ} {A : Type*} (f : Fin m → A) (g : Fin n → A)
    (port : Fin n) (word : A) :
    Fin.addCases (motive := fun _ => A) f (Function.update g port word) =
      Function.update (Fin.addCases (motive := fun _ => A) f g) (Fin.natAdd m port) word := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.addCases_left]
    have distinct : Fin.castAdd n j ≠ Fin.natAdd m port := by
      intro eq
      have values := congrArg Fin.val eq
      change j.val=m+port.val at values
      omega
    rw [Function.update_of_ne distinct,Fin.addCases_left]
  · intro j
    rw [Fin.addCases_right]
    by_cases same : j=port
    · subst j
      rw [Function.update_self,Function.update_self]
    · have distinct : Fin.natAdd m j ≠ Fin.natAdd m port :=
        fun eq => same (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
      rw [Function.update_of_ne same,Function.update_of_ne distinct,Fin.addCases_right]

private theorem rawThinGraphField (fields : Fin 4 → RawThinGraphWord) (field : Fin 3)
    (word : RawThinGraphWord) (bits : List Bool)
    (cap : ℕ) (carry : RawThinGraphWord) (candidate seen suffix : RawThinEndpointWord) :
    let edited := Function.update fields (Fin.castAdd 1 field) word
    let target := Fin.castAdd 2 (Fin.castAdd 4 (Fin.natAdd 62 (Fin.castAdd 7 field)))
    (steinerUnaryThinAdmissionHistoryStepStart edited bits cap carry candidate seen suffix).stk =
      Function.update (steinerUnaryThinAdmissionHistoryStepStart fields bits cap carry candidate seen suffix).stk
        target (word.map Sum.inl) := by
  intro edited target
  let frame (query : Fin 4 → RawThinGraphWord) := steinerUnaryThinClassifierBinaryFrameStart query bits cap carry
  let binary (query : Fin 4 → RawThinGraphWord) := steinerUnaryThinBinaryAdmissionStart query bits cap carry []
  let history (query : Fin 4 → RawThinGraphWord) :=
    steinerUnaryThinBinaryHistoryAdmissionStart query bits cap carry candidate seen suffix
  let low : Fin 62 → RawThinWord := (steinerUnaryThinAdmissionStart ((frame fields).stk 6) []).stk
  let high (query : Fin 4 → RawThinGraphWord) (i : Fin 10) : RawThinWord :=
    ((frame query).stk (if i.val<6 then Fin.castAdd 1 i else i.succ)).map Sum.inl
  have binaryLayout (query : Fin 4 → RawThinGraphWord) : (binary query).stk =
      Fin.addCases (motive := fun _ => RawThinWord) low (high query) := rfl
  have highMatch : high edited = Function.update (high fields) (Fin.castAdd 7 field) (word.map Sum.inl) := by
    fin_cases field <;> funext i <;> fin_cases i <;> rfl
  let binaryPort := Fin.natAdd 62 (Fin.castAdd 7 field)
  have binaryMatch : (binary edited).stk = Function.update (binary fields).stk binaryPort (word.map Sum.inl) := by
    rw [binaryLayout,binaryLayout,highMatch,rawThinExtendHighUpdate]
  let archived := steinerUnaryThinHistoryFrameStart candidate seen suffix
  let reply := (archived.stk 4).map (Sum.inr : SteinerForestScheduledLegEndpointSymbol → RawThinSymbol)
  let saved (i : Fin 4) : RawThinWord := (archived.stk (Fin.castAdd 1 i)).map Sum.inr
  have historyLayout (query : Fin 4 → RawThinGraphWord) : (history query).stk =
      Fin.addCases (motive := fun _ => RawThinWord) (Function.update (binary query).stk 54 reply) saved := rfl
  have apart : binaryPort ≠ (54 : Fin 72) := by
    intro eq
    have positions := congrArg Fin.val eq
    change 62+field.val=54 at positions
    omega
  have historyMatch : (history edited).stk =
      Function.update (history fields).stk (Fin.castAdd 4 binaryPort) (word.map Sum.inl) := by
    rw [historyLayout,historyLayout,binaryMatch,Function.update_comm apart,
      rawThinExtendLowUpdate]
  change Fin.addCases (m := 76) (n := 2) (motive := fun _ => RawThinWord) (history edited).stk (fun _ => []) =
    Function.update
      (Fin.addCases (m := 76) (n := 2) (motive := fun _ => RawThinWord) (history fields).stk (fun _ => []))
      target (word.map Sum.inl)
  rw [historyMatch]
  exact rawThinExtendLowUpdate (m := 76) (n := 2) (history fields).stk (fun _ => [])
    (Fin.castAdd 4 binaryPort) (word.map Sum.inl)

private theorem rawThinRequestField (graph query probes : RawThinGraphWord) (bits : List Bool)
    (cap : ℕ) (carry : RawThinGraphWord) (candidate seen suffix : RawThinEndpointWord) :
    (steinerUnaryThinAdmissionHistoryStepStart ![graph,query,probes,[]] bits cap carry candidate seen suffix).stk =
      Function.update
        (steinerUnaryThinAdmissionHistoryStepStart ![graph,[],probes,[]] bits cap carry candidate seen suffix).stk
        63 (query.map Sum.inl) := by
  have update : Function.update (![graph,[],probes,[]] : Fin 4 → RawThinGraphWord) 1 query =
      ![graph,query,probes,[]] := by
    funext i
    fin_cases i <;> rfl
  have chart := rawThinGraphField ![graph,[],probes,[]] 1 query bits cap carry candidate seen suffix
  change (steinerUnaryThinAdmissionHistoryStepStart
      (Function.update (![graph,[],probes,[]] : Fin 4 → RawThinGraphWord) 1 query)
      bits cap carry candidate seen suffix).stk = _ at chart
  rw [update] at chart
  exact chart

/-- Supplying the vertex probes changes only their dedicated native tape. -/
theorem steinerUnaryThinRawArrivalStepStart_setProbes (graph probes : RawThinGraphWord) (bits : List Bool)
    (cap : ℕ) (carry : RawThinGraphWord) (candidate seen suffix : RawThinEndpointWord) :
    (steinerUnaryThinRawArrivalStepStart graph probes bits cap carry candidate seen suffix).stk =
      Function.update (steinerUnaryThinRawArrivalStepStart graph [] bits cap carry candidate seen suffix).stk
        64 (probes.map Sum.inl) := by
  have update : Function.update (![graph,[],[],[]] : Fin 4 → RawThinGraphWord) 2 probes =
      ![graph,[],probes,[]] := by
    funext i
    fin_cases i <;> rfl
  have chart := rawThinGraphField ![graph,[],[],[]] 2 probes bits cap carry candidate seen suffix
  change (steinerUnaryThinAdmissionHistoryStepStart
      (Function.update (![graph,[],[],[]] : Fin 4 → RawThinGraphWord) 2 probes)
      bits cap carry candidate seen suffix).stk =
        Function.update (steinerUnaryThinAdmissionHistoryStepStart ![graph,[],[],[]]
          bits cap carry candidate seen suffix).stk 64 (probes.map Sum.inl) at chart
  rw [update] at chart
  change rawThinTapes (steinerUnaryThinAdmissionHistoryStepStart ![graph,[],probes,[]]
    bits cap carry candidate seen suffix).stk = _
  rw [chart]
  exact rawThinExtendLowUpdate (m := 78) (n := 2)
    (steinerUnaryThinAdmissionHistoryStepStart ![graph,[],[],[]] bits cap carry candidate seen suffix).stk
    (fun _ => []) 64 (probes.map Sum.inl)

private theorem rawThinEncodeMount (low : Fin 78 → RawThinWord) (query : RawThinWord) :
    StackIndexEmbedding.tapesAt rawThinEncodeSlots ![low 72,[],[],query] (rawThinTapes low) =
      rawThinTapes (Function.update low 63 query) := by
  funext port
  by_cases request : port = 72
  · subst port
    change (StackIndexEmbedding.tapesAt rawThinEncodeSlots _ _) (rawThinEncodeSlots 0)=_
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  by_cases output : port = 63
  · subst port
    change (StackIndexEmbedding.tapesAt rawThinEncodeSlots _ _) (rawThinEncodeSlots 3)=_
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  by_cases left : port = 78
  · subst port
    change (StackIndexEmbedding.tapesAt rawThinEncodeSlots _ _) (rawThinEncodeSlots 1)=_
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  by_cases right : port = 79
  · subst port
    change (StackIndexEmbedding.tapesAt rawThinEncodeSlots _ _) (rawThinEncodeSlots 2)=_
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  have outside (i : Fin 4) : rawThinEncodeSlots i ≠ port := by
    fin_cases i <;> exact Ne.symm (by assumption)
  rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
  have unchanged (p : RawThinPorts) (ne : p ≠ 63) :
      rawThinTapes low p = rawThinTapes (Function.update low 63 query) p := by
    refine Fin.addCases ?_ ?_ p ne
    · intro j off
      simp only [rawThinTapes,Fin.addCases_left]
      have skip : j ≠ (63 : Fin 78) := by
        intro atQuery
        subst j
        exact off rfl
      rw [Function.update_of_ne skip]
    · intro j _
      simp only [rawThinTapes,Fin.addCases_right]
  exact unchanged port output

private theorem rawThinEncodingStart (graph probes : RawThinGraphWord) (bits : List Bool)
    (cap : ℕ) (carry : RawThinGraphWord) (candidate seen suffix : RawThinEndpointWord) :
    let before := steinerUnaryThinAdmissionHistoryStepStart ![graph,[],probes,[]] bits cap carry candidate seen suffix
    StackIndexEmbedding.mountedReturn rawThinEncodeSlots rawThinEncodeTag rawThinAdmitEntry
      (rawThinTapes before.stk) (steinerUnaryThinRequestEncodingStart (candidate.map Sum.inr) []) =
      steinerUnaryThinRawArrivalStepStart graph probes bits cap carry candidate seen suffix := by
  intro before
  change (⟨some RawThinHost.main,RawThinHost.initialState,
    StackIndexEmbedding.tapesAt rawThinEncodeSlots
      (fun i => ((![candidate.map Sum.inr,[],[],[]] : Fin 4 → RawThinWord) i).map id)
      (rawThinTapes before.stk)⟩ : RawThinHost.Cfg) = _
  have original : before.stk 72 = candidate.map Sum.inr := rfl
  have empty : before.stk 63 = [] := rfl
  have noChange : Function.update before.stk 63 [] = before.stk := Function.update_eq_self_iff.mpr empty.symm
  simp only [List.map_id,← original,rawThinEncodeMount,noChange]
  rfl

private theorem rawThinEncoded (graph query probes : RawThinGraphWord) (bits : List Bool)
    (cap : ℕ) (carry : RawThinGraphWord) (candidate seen suffix : RawThinEndpointWord) :
    let before := steinerUnaryThinAdmissionHistoryStepStart ![graph,[],probes,[]] bits cap carry candidate seen suffix
    let after := steinerUnaryThinAdmissionHistoryStepStart ![graph,query,probes,[]] bits cap carry candidate seen suffix
    StackIndexEmbedding.mountedReturn rawThinEncodeSlots rawThinEncodeTag rawThinAdmitEntry
      (rawThinTapes before.stk) (steinerUnaryThinRequestEncodingHalted (candidate.map Sum.inr) (query.map Sum.inl)) =
      rawThinAdmitCfg (some rawThinAdmitEntry) after := by
  intro before after
  change (⟨some rawThinAdmitEntry,(RawThinEncode.initialState,RawThinAdmit.initialState),
    StackIndexEmbedding.tapesAt rawThinEncodeSlots
      (fun i => ((![candidate.map Sum.inr,[],[],query.map Sum.inl] : Fin 4 → RawThinWord) i).map id)
      (rawThinTapes before.stk)⟩ : RawThinHost.Cfg) = _
  have initial : after.var = RawThinAdmit.initialState := rfl
  have original : before.stk 72 = candidate.map Sum.inr := rfl
  have prepared : after.stk = Function.update before.stk 63 (query.map Sum.inl) :=
    rawThinRequestField graph query probes bits cap carry candidate seen suffix
  simp only [List.map_id,← original,rawThinEncodeMount,← prepared,rawThinAdmitCfg,initial]

private def rawThinThen {first middle last : RawThinHost.Cfg} {m n : ℕ}
    (before : RawThinRun first middle m) (after : RawThinRun middle last n) : RawThinRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The next original arrival is encoded, tested and added to the reversed
history by the actual native program, with the request encoding charged. -/
noncomputable def steinerUnaryThinRawArrivalStepMachine_run {n : ℕ}
    (graph past : List (Fin n × Fin n)) (demand : Fin n × Fin n) (bits : List Bool)
    (carry : RawThinGraphWord) (suffix : RawThinEndpointWord) :
    let threshold := binaryWordValue bits
    let prior := (thinStandaloneArrivals graph.toFinset threshold past).reverse
    let next := (thinStandaloneArrivals graph.toFinset threshold (past++[demand])).reverse
    let candidate := steinerForestOriginalRoundArrivalWord demand
    let saved := prior.flatMap steinerForestOriginalRoundArrivalWord
    let changed := next.flatMap steinerForestOriginalRoundArrivalWord
    let graphWord := steinerUnaryOriginalLateGraph graph
    let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
    let ready := steinerUnaryThinClassifierFrameFields graph demand threshold
    let fits := (reachInterval graph.toFinset demand).card ≤ threshold
    let mode : SteinerLateIntervalRoute n := if fits then .thin else .missedThick
    let keep := decide fits && steinerForestOriginalDemandFresh demand prior
    let admit := (6*n*(prior.length+1)+8)+((2*n+4)*bits.length+2+
      (3*(2*n*(graph.length+n)+4*n+8)+17)+1+
      steinerUnaryThinAdmissionClock.eval (n+graph.length+prior.length)+1)+1
    let time := (6*n+3)+(admit+1+(6*n+5)+1)+1
    Σ result : RawThinHost.Cfg, Subtype
      (fun _ : RawThinRun (steinerUnaryThinRawArrivalStepStart graphWord probes bits n carry candidate saved suffix)
        result time => result.l=none ∧
        result.stk 48=(steinerUnaryLateIntervalRouteReply mode carry).map Sum.inl ∧
        result.stk 54=(steinerForestOriginalDemandFreshAnswer demand prior suffix).map Sum.inr ∧
        result.stk 61=[steinerUnaryThinAdmissionFlag keep] ∧ result.stk 65=(ready 3).map Sum.inl ∧
        result.stk 71=(List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl ∧
        result.stk 72=candidate.map Sum.inr ∧ result.stk 73=changed.map Sum.inr ∧
        result.stk 78=[] ∧ result.stk 79=[]) := by
  intro threshold prior next candidate saved changed graphWord probes ready fits mode keep admit time
  let query := steinerUnaryOriginalLateDemand demand
  let before := steinerUnaryThinAdmissionHistoryStepStart ![graphWord,[],probes,[]] bits n carry candidate saved suffix
  let after := steinerUnaryThinAdmissionHistoryStepStart ![graphWord,query,probes,[]] bits n carry candidate saved suffix
  have encode := steinerUnaryThinRequestEncodingOriginal_run demand []
  change EvalsToInTime RawThinEncode.step
    (steinerUnaryThinRequestEncodingStart (candidate.map Sum.inr) [])
    (some (steinerUnaryThinRequestEncodingHalted (candidate.map Sum.inr) (query.map Sum.inl++[]))) _ at encode
  rw [List.append_nil] at encode
  have encoded := StackIndexEmbedding.mountedReturn_run rawThinEncodeSlots rawThinEncodeTag rawThinAdmitEntry
    (rawThinTapes before.stk) (base := RawThinEncode.m) (host := rawThinProgram) (fun _ => rfl) encode
  rw [rawThinEncodingStart graphWord probes bits n carry candidate saved suffix,
    rawThinEncoded graphWord query probes bits n carry candidate saved suffix] at encoded
  obtain ⟨closed,run,halted,classReply,historyReply,flag,clipped,cap,request,history⟩ :=
    steinerUnaryThinAdmissionHistoryStepMachine_run graph past demand bits carry suffix
  change EvalsToInTime RawThinAdmit.step after (some closed) _ at run
  have admitted := StackIndexEmbedding.mountedReturn_run rawThinAdmitSlots rawThinAdmitTag .finish
    (fun _ => []) (base := RawThinAdmit.m) (host := rawThinProgram) (fun _ => rfl) run
  have done := rawThinAdmitTag.returningConfiguration_label_of_halt .finish closed halted
  rw [rawThinAdmitMounted after rawThinAdmitEntry rfl,rawThinAdmitMounted closed .finish done] at admitted
  let last := rawThinAdmitCfg none closed
  have finish : RawThinRun (rawThinAdmitCfg (some .finish) closed) last 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  refine ⟨last,rawThinThen (rawThinThen encoded admitted) finish,
    rfl,classReply,historyReply,flag,clipped,cap,request,history,rfl,rfl⟩

end OnlineReachabilityPreservers
