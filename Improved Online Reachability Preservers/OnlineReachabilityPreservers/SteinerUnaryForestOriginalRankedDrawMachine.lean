import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalCopiedAddressMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalSeedReplyMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRankedTierJoinedMachine

/-! Join the original graph's copied addresses with one original fair-tape reply. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A successful original reply pairs exactly one draw with each copied capacity address. -/
inductive SteinerForestOriginalRankedDrawReply where
  | sampleShort
  | decodeShort (unread : List Bool)
  | words (packet : SteinerForestRankedDrawJoinInput)

/-- The seed reader supplies the root and prefix draws, or the exact exhaustion reply. -/
def SteinerForestOriginalRankedDrawReply.seedReply : SteinerForestOriginalRankedDrawReply → SteinerForestSeedReply
  | .sampleShort => .sampleShort
  | .decodeShort unread => .decodeShort unread
  | .words packet => .words packet.root packet.draws packet.suffix

private def originalRankedControl {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    List SteinerSeedLowCellLookupSymbol :=
  steinerForestOriginalCopiedAddressControls ((forestScale graph.toFinset h).log2+1) coords.tier

private def originalRankedRows (pairs : List (ℕ × ℕ)) : List SteinerSeedLowCellLookupSymbol :=
  ((encodeSteinerUnaryForestCopiedRankRows pairs).map Sum.inr).map steinerForestCopiedAddressFrameWire

/-- The two original machines provide the exact operands needed by the ranked join. -/
structure SteinerForestOriginalRankedDrawCorrespondence (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply) : Prop where
  seed : encodeSteinerForestSeedReply reply.seedReply = (steinerUnaryForestOriginalSeedLegAnswer h graph tape coords).map Sum.inr
  addresses : match reply with
    | .words packet => steinerUnaryForestOriginalCopiedAddressAnswer h graph coords = originalRankedControl h graph coords++originalRankedRows packet.pairs
    | _ => True

/-- On a successful original decode the two native outputs match the canonical typed join packet. -/
theorem steinerForestOriginalRankedDrawCorrespondence_words (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) {fields}
    (decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = some fields) :
    ∃ suffix, SteinerForestOriginalRankedDrawCorrespondence h graph (List.ofFn seed++unread)
      ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
      (.words (steinerForestRankedDrawJoinInputOfCells h graph.toFinset trial root tier side node (fields.1.map steinerSeedValueWord) suffix)) := by
  obtain ⟨suffix,encoded⟩ := encodeSteinerForestSeedReply_words_original h graph seed unread trial root tier side node decoded
  refine ⟨suffix,⟨encoded,?_⟩⟩
  let packet := steinerForestRankedDrawJoinInputOfCells h graph.toFinset trial root tier side node (fields.1.map steinerSeedValueWord) suffix
  change steinerUnaryForestOriginalCopiedAddressAnswer h graph ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩ =
    steinerForestOriginalCopiedAddressControls ((forestScale graph.toFinset h).log2+1) tier.val++originalRankedRows packet.pairs
  rw [steinerUnaryForestOriginalCopiedAddressAnswer_original]
  change _ = _++originalRankedRows (steinerForestCopiedRankPairs (steinerForestCopyRankOffset n h root.val side) side
    (steinerHistoryPrefixRanks n h (node.val.map Fin.val)))
  rw [steinerForestCopiedRankPairs_original]
  rfl

/-- Every finite original tape supplies a corresponding ranked reply, including both exhaustion cases. -/
theorem steinerForestOriginalRankedDrawCorrespondence_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    ∃ reply, SteinerForestOriginalRankedDrawCorrespondence h graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩ reply := by
  by_cases short : tape.length < steinerBitBudget graph.toFinset h
  · exact ⟨.sampleShort,encodeSteinerForestSeedReply_sampleShort_original h graph tape trial root tier side node short,trivial⟩
  let size := steinerBitBudget graph.toFinset h
  let saved := tape.take size
  have full : size ≤ tape.length := Nat.le_of_not_gt short
  have length : saved.length = size := by simp [saved,Nat.min_eq_left full]
  let seed (i : Fin size) := saved.get (Fin.cast length.symm i)
  have measured : List.ofFn seed = saved := by
    apply List.ext_getElem
    · simp [length]
    · intro i _ _
      simp only [List.getElem_ofFn,seed,List.get_eq_getElem,Fin.val_cast]
  let unread := tape.drop size
  have original : List.ofFn seed++unread = tape := by rw [measured]; exact List.take_append_drop size tape
  rw [← original]
  cases decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) with
  | none => exact ⟨.decodeShort unread,encodeSteinerForestSeedReply_decodeShort_original h graph seed unread trial root tier side node decoded,trivial⟩
  | some fields =>
    obtain ⟨_,valid⟩ := steinerForestOriginalRankedDrawCorrespondence_words h graph seed unread trial root tier side node decoded
    exact ⟨_,valid⟩

abbrev SteinerForestOriginalRankedDrawSymbol := SteinerForestRankedDrawJoinSymbol ⊕ (SteinerSeedLowCellLookupSymbol ⊕ Unit)
private abbrev OriginalRankedSymbol := SteinerForestOriginalRankedDrawSymbol

private def originalRankedDivider : OriginalRankedSymbol := Sum.inr (Sum.inr ())
private def originalRankedRank (a : Unit ⊕ Option Bool) : OriginalRankedSymbol := Sum.inl (Sum.inr (Sum.inl a))
private def originalRankedReply (a : SteinerForestSeedReplySymbol) : OriginalRankedSymbol := Sum.inl (Sum.inr (Sum.inr a))
private def originalRankedWordStart : OriginalRankedSymbol := originalRankedReply (Sum.inl .words)
private def originalRankedJoinSep : OriginalRankedSymbol := Sum.inl (Sum.inl ())

private def originalRankedAddressWire : SteinerSeedLowCellLookupSymbol → OriginalRankedSymbol
  | .inr (.inr (.inl false)) => originalRankedRank (Sum.inl ())
  | .inr (.inr (.inr (.inr a))) => originalRankedRank (Sum.inr a)
  | letter => Sum.inr (Sum.inl letter)

private def originalRankedReadAddress : OriginalRankedSymbol → Option SteinerSeedLowCellLookupSymbol
  | .inl (.inr (.inl a)) => some (steinerForestSeedPositionRankWire a)
  | .inr (.inl a) => some a
  | _ => none

private def originalRankedReadReply : OriginalRankedSymbol → Option SteinerForestSeedReplySymbol
  | .inl (.inr (.inr a)) => some a
  | _ => none

private def originalRankedControlSep : OriginalRankedSymbol := originalRankedAddressWire (Sum.inl ())
private def originalRankedTally : OriginalRankedSymbol := originalRankedRank (Sum.inr (some true))
private def originalRankedTallies (n : ℕ) : List OriginalRankedSymbol := List.replicate n originalRankedTally

/-- Two raw views of the same graph and leg supply the address scan and the original fair-tape reader. -/
def encodeSteinerUnaryForestOriginalRankedDraw {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List SteinerForestOriginalRankedDrawSymbol :=
  (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).map originalRankedAddressWire++originalRankedDivider::
    (encodeSteinerUnaryForestOriginalSeedReply graph tape coords).map originalRankedReply

/-- Only a successful sample goes to the join, and its result retains the width and tier. -/
def steinerUnaryForestOriginalRankedDrawAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    SteinerForestOriginalRankedDrawReply → List SteinerForestOriginalRankedDrawSymbol
  | .words packet => (originalRankedControl h graph coords).map originalRankedAddressWire++(steinerUnaryForestRankedDrawJoinAnswer packet).map Sum.inl
  | .sampleShort => (steinerForestSeedReplyFrame .sampleShort).map originalRankedReply
  | .decodeShort unread => (steinerForestSeedReplyFrame (.decodeShort unread)).map originalRankedReply

private abbrev OriginalRankedAddress (h : ℕ) := steinerUnaryForestOriginalCopiedAddressMachine h
private abbrev OriginalRankedReader (h : ℕ) := steinerUnaryForestOriginalSeedReplyMachine h
private abbrev OriginalRankedJoin := steinerUnaryForestRankedDrawJoinMachine
private abbrev OriginalRankedAddressLabel := (OriginalRankedAddress 0).Λ
private abbrev OriginalRankedAddressRegister := (OriginalRankedAddress 0).σ
private abbrev OriginalRankedReaderLabel := (OriginalRankedReader 0).Λ
private abbrev OriginalRankedReaderRegister := (OriginalRankedReader 0).σ
private instance : Fintype OriginalRankedAddressLabel := (OriginalRankedAddress 0).ΛFin
private instance : Fintype OriginalRankedAddressRegister := (OriginalRankedAddress 0).σFin
private instance : Fintype OriginalRankedReaderLabel := (OriginalRankedReader 0).ΛFin
private instance : Fintype OriginalRankedReaderRegister := (OriginalRankedReader 0).σFin
private instance : Fintype OriginalRankedJoin.Λ := OriginalRankedJoin.ΛFin
private instance : Fintype OriginalRankedJoin.σ := OriginalRankedJoin.σFin

private inductive OriginalRankedMove where
  | saveAddress | saveReply | feedAddress | saveWidth | saveTier | savePairs | feedReply | feedPairs
  | emitControls | saveFailure | emitFailure
  deriving DecidableEq

private instance : Fintype OriginalRankedMove where
  elems := {.saveAddress,.saveReply,.feedAddress,.saveWidth,.saveTier,.savePairs,.feedReply,.feedPairs,.emitControls,.saveFailure,.emitFailure}
  complete phase := by cases phase <;> decide

private inductive OriginalRankedLabel where
  | move (phase : OriginalRankedMove) | read (label : OriginalRankedReaderLabel) | address (label : OriginalRankedAddressLabel)
  | join (label : OriginalRankedJoin.Λ) | inspect | discard
  deriving Fintype

private abbrev OriginalRankedRegister :=
  Option OriginalRankedSymbol × OriginalRankedReaderRegister × OriginalRankedAddressRegister × OriginalRankedJoin.σ
private abbrev OriginalRankedCode := StackMachineTag.Program (Fin 39) OriginalRankedSymbol OriginalRankedLabel OriginalRankedRegister

private def originalRankedRegister (seen : Option OriginalRankedSymbol) : OriginalRankedRegister :=
  (seen,(OriginalRankedReader 0).initialState,(OriginalRankedAddress 0).initialState,OriginalRankedJoin.initialState)
private def originalRankedInitial := originalRankedRegister none
private def originalRankedReaderLabel : OriginalRankedLabel := .read (OriginalRankedReader 0).main
private def originalRankedAddressLabel : OriginalRankedLabel := .address (OriginalRankedAddress 0).main
private def originalRankedJoinLabel : OriginalRankedLabel := .join OriginalRankedJoin.main

private def originalRankedReaderSlots : Fin 36 ↪ Fin 39 := Fin.castLEEmb (by decide)
private def originalRankedAddressSlots : Fin 28 ↪ Fin 39 := Fin.castLEEmb (by decide)
private def originalRankedJoinSlots : Fin 4 ↪ Fin 39 := Fin.castLEEmb (by decide)

private def originalRankedReadTag : StackMachineTag SteinerForestSeedReplySymbol OriginalRankedSymbol OriginalRankedReaderLabel
    OriginalRankedLabel OriginalRankedReaderRegister OriginalRankedRegister where
  writeSymbol := originalRankedReply
  readSymbol := originalRankedReadReply
  writeRegister r := (none,r,(OriginalRankedAddress 0).initialState,OriginalRankedJoin.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .read
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRankedAddressTag : StackMachineTag SteinerSeedLowCellLookupSymbol OriginalRankedSymbol OriginalRankedAddressLabel
    OriginalRankedLabel OriginalRankedAddressRegister OriginalRankedRegister where
  writeSymbol := originalRankedAddressWire
  readSymbol := originalRankedReadAddress
  writeRegister r := (none,(OriginalRankedReader 0).initialState,r,OriginalRankedJoin.initialState)
  readRegister := fun r => r.2.2.1
  writeLabel := .address
  read_written_symbol a := by
    rcases a with _ | (_ | (b | (_ | _))) <;> try rfl
    cases b <;> rfl
  read_written_register _ := rfl

private def originalRankedJoinTag : StackMachineTag SteinerForestRankedDrawJoinSymbol OriginalRankedSymbol OriginalRankedJoin.Λ
    OriginalRankedLabel OriginalRankedJoin.σ OriginalRankedRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.getLeft?
  writeRegister r := (none,(OriginalRankedReader 0).initialState,(OriginalRankedAddress 0).initialState,r)
  readRegister := fun r => r.2.2.2
  writeLabel := .join
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRankedTransfer (source destination : Fin 39) (apart : source ≠ destination) (delimiter : Option OriginalRankedSymbol)
    (insert : List OriginalRankedSymbol) (phase : OriginalRankedMove) (after : Option OriginalRankedLabel) :
    StackPrefixMove (Fin 39) OriginalRankedSymbol OriginalRankedLabel OriginalRankedRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := originalRankedInitial
  record := originalRankedRegister
  read := Prod.fst
  read_record _ := rfl

private def originalRankedMove : OriginalRankedMove → StackPrefixMove (Fin 39) OriginalRankedSymbol OriginalRankedLabel OriginalRankedRegister
  | .saveAddress => originalRankedTransfer 32 36 (by decide) (some originalRankedDivider) [] .saveAddress (some originalRankedReaderLabel)
  | .saveReply => originalRankedTransfer 17 37 (by decide) none [] .saveReply (some (.move .feedAddress))
  | .feedAddress => originalRankedTransfer 36 5 (by decide) none [] .feedAddress (some originalRankedAddressLabel)
  | .saveWidth => originalRankedTransfer 0 36 (by decide) (some originalRankedControlSep) [originalRankedControlSep] .saveWidth (some (.move .saveTier))
  | .saveTier => originalRankedTransfer 0 36 (by decide) (some originalRankedControlSep) [originalRankedControlSep] .saveTier (some (.move .savePairs))
  | .savePairs => originalRankedTransfer 0 38 (by decide) none [] .savePairs (some (.move .feedReply))
  | .feedReply => originalRankedTransfer 37 0 (by decide) none [originalRankedJoinSep] .feedReply (some (.move .feedPairs))
  | .feedPairs => originalRankedTransfer 38 0 (by decide) none [] .feedPairs (some originalRankedJoinLabel)
  | .emitControls => originalRankedTransfer 36 0 (by decide) none [] .emitControls none
  | .saveFailure => originalRankedTransfer 17 37 (by decide) none [] .saveFailure (some (.move .emitFailure))
  | .emitFailure => originalRankedTransfer 37 0 (by decide) none [] .emitFailure none

private def originalRankedNext (label : OriginalRankedLabel) : OriginalRankedCode := load (fun _ => originalRankedInitial) (goto fun _ => label)

private def originalRankedProgram (h : ℕ) : OriginalRankedLabel → OriginalRankedCode
  | .move phase => (originalRankedMove phase).code
  | .read label => StackIndexEmbedding.statement originalRankedReaderSlots
    (originalRankedReadTag.returningStatement .inspect ((OriginalRankedReader h).m label))
  | .address label => StackIndexEmbedding.statement originalRankedAddressSlots
    (originalRankedAddressTag.returningStatement (.move .saveWidth) ((OriginalRankedAddress h).m label))
  | .join label => StackIndexEmbedding.statement originalRankedJoinSlots
    (originalRankedJoinTag.returningStatement (.move .emitControls) (OriginalRankedJoin.m label))
  | .inspect => pop 17 (fun _ => originalRankedRegister) <| push 17 (fun r => r.1.getD originalRankedDivider) <|
    branch (fun r => decide (r.1 = some originalRankedWordStart))
      (originalRankedNext (.move .saveReply)) (originalRankedNext .discard)
  | .discard => pop 36 (fun _ => originalRankedRegister) <|
    branch (fun r => r.1.isSome) (originalRankedNext .discard) (originalRankedNext (.move .saveFailure))

/-- Mount both original-input sources and run the ranked draw join only on a successful sample. -/
abbrev steinerUnaryForestOriginalRankedDrawMachine (h : ℕ) : FinTM2 where
  K := Fin 39
  k₀ := 32
  k₁ := 0
  Γ _ := OriginalRankedSymbol
  Λ := OriginalRankedLabel
  σ := OriginalRankedRegister
  m := originalRankedProgram h
  main := .move .saveAddress
  initialState := originalRankedInitial

private def originalRankedTapes (fields : List (Fin 39 × List OriginalRankedSymbol)) : Fin 39 → List OriginalRankedSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def originalRankedCfg (h : ℕ) (label : Option OriginalRankedLabel) (fields : List (Fin 39 × List OriginalRankedSymbol)) :
    (steinerUnaryForestOriginalRankedDrawMachine h).Cfg := ⟨label,originalRankedInitial,originalRankedTapes fields⟩

private abbrev OriginalRankedRun {h : ℕ} (first last : (steinerUnaryForestOriginalRankedDrawMachine h).Cfg) (steps : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalRankedDrawMachine h).step first (some last) steps

private def originalRankedThen {h : ℕ} {a b c : (steinerUnaryForestOriginalRankedDrawMachine h).Cfg} {x y : ℕ}
    (first : OriginalRankedRun (h := h) a b x) (last : OriginalRankedRun (h := h) b c y) : OriginalRankedRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def originalRankedMoveAll (h : ℕ) (phase : OriginalRankedMove) (word : List OriginalRankedSymbol)
    (before after : List (Fin 39 × List OriginalRankedSymbol)) (delimiter : (originalRankedMove phase).delimiter = none)
    (input : originalRankedTapes before (originalRankedMove phase).source = word)
    (shape : (originalRankedMove phase).afterTapes word [] (originalRankedTapes before) = originalRankedTapes after) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move phase)) before) (originalRankedCfg h (originalRankedMove phase).after after)
      (word.length+1) := by
  let part := originalRankedMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have register : part.initial = originalRankedInitial := by cases phase <;> rfl
  have entry : originalRankedProgram h part.again = part.code := by rw [label]; rfl
  have run := part.runAll (host := originalRankedProgram h) entry word (originalRankedTapes before) input delimiter
  rw [label,register,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private def originalRankedSplit (h : ℕ) (phase : OriginalRankedMove) (word tail : List OriginalRankedSymbol) (mark : OriginalRankedSymbol)
    (before after : List (Fin 39 × List OriginalRankedSymbol)) (delimiter : (originalRankedMove phase).delimiter = some mark)
    (clean : mark ∉ word) (input : originalRankedTapes before (originalRankedMove phase).source = word++mark::tail)
    (shape : (originalRankedMove phase).afterTapes word (mark::tail) (originalRankedTapes before) = originalRankedTapes after) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move phase)) before) (originalRankedCfg h (originalRankedMove phase).after after)
      (word.length+1) := by
  let part := originalRankedMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have register : part.initial = originalRankedInitial := by cases phase <;> rfl
  have entry : originalRankedProgram h part.again = part.code := by rw [label]; rfl
  have allowed (token : OriginalRankedSymbol) (mem : token ∈ word) : part.accept (some token) = true := by
    have ne : token ≠ mark := fun eq => clean (eq ▸ mem)
    simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter,ne]
  have stop : part.accept (mark::tail).head? = false := by simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter]
  have run := part.run (host := originalRankedProgram h) entry word (mark::tail) (originalRankedTapes before) input allowed stop
  rw [label,register,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private def originalRankedAddressInput {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) : List OriginalRankedSymbol :=
  (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).map originalRankedAddressWire

private def originalRankedSeedInput {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List OriginalRankedSymbol :=
  (encodeSteinerUnaryForestOriginalSeedReply graph tape coords).map originalRankedReply

private def originalRankedReplyWord (reply : SteinerForestOriginalRankedDrawReply) : List OriginalRankedSymbol :=
  (steinerForestSeedReplyFrame reply.seedReply).map originalRankedReply

private theorem originalRankedAddressClean (word : List SteinerSeedLowCellLookupSymbol) :
    originalRankedDivider ∉ word.map originalRankedAddressWire := by
  intro mem
  obtain ⟨token,_,eq⟩ := List.mem_map.mp mem
  rcases token with _ | (_ | (b | (_ | _))) <;> try cases eq
  cases b <;> cases eq

private def originalRankedPrepare (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    let addr := originalRankedAddressInput graph coords
    let seed := originalRankedSeedInput graph tape coords
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .saveAddress)) [(32,encodeSteinerUnaryForestOriginalRankedDraw graph tape coords)])
      (originalRankedCfg h (some originalRankedReaderLabel) [(32,seed),(36,addr.reverse)]) (addr.length+1) := by
  let addr := originalRankedAddressInput graph coords
  let seed := originalRankedSeedInput graph tape coords
  let start : List (Fin 39 × List OriginalRankedSymbol) := [(32,addr++originalRankedDivider::seed)]
  let saved : List (Fin 39 × List OriginalRankedSymbol) := [(32,seed),(36,addr.reverse)]
  have clean : originalRankedDivider ∉ addr := originalRankedAddressClean _
  exact originalRankedSplit h .saveAddress addr seed originalRankedDivider start saved rfl clean rfl (by
    change Function.update (Function.update (originalRankedTapes start) 36 ([]++addr.reverse++[])) 32 seed = _
    simp only [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl)

private noncomputable def originalRankedRead (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) (archive : List OriginalRankedSymbol) :
    let raw := encodeSteinerUnaryForestOriginalSeedReply graph tape coords
    OriginalRankedRun (h := h) (originalRankedCfg h (some originalRankedReaderLabel) [(32,originalRankedSeedInput graph tape coords),(36,archive)])
      (originalRankedCfg h (some .inspect) [(17,originalRankedReplyWord reply),(36,archive)])
      ((steinerUnaryForestOriginalSeedReplyClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalSeedReply graph tape coords
  let out := steinerForestSeedReplyFrame reply.seedReply
  let extra := originalRankedTapes [(36,archive)]
  have spare (slot : Fin 36) : extra (originalRankedReaderSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedReaderSlots originalRankedReadTag .inspect extra spare
    (initList (OriginalRankedReader h) raw) 32 raw originalRankedReaderLabel originalRankedInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedReaderSlots originalRankedReadTag .inspect extra spare
    (haltList (OriginalRankedReader h) out) 17 out .inspect originalRankedInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalRankedReader h) raw (some out) ((steinerUnaryForestOriginalSeedReplyClock h).eval raw.length) :=
    steinerUnaryForestOriginalSeedReplyMachine_run h graph tape coords reply.seedReply valid.seed
  have run := StackIndexEmbedding.mountedReturn_run originalRankedReaderSlots originalRankedReadTag .inspect extra
    (base := (OriginalRankedReader h).m) (host := originalRankedProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def originalRankedReplyExit : SteinerForestOriginalRankedDrawReply → OriginalRankedLabel
  | .words _ => .move .saveReply
  | _ => .discard

private def originalRankedTick (h : ℕ) (label : OriginalRankedLabel) (next : Option OriginalRankedLabel)
    (before after : List (Fin 39 × List OriginalRankedSymbol))
    (transition : TM2.stepAux (originalRankedProgram h label) originalRankedInitial (originalRankedTapes before) = originalRankedCfg h next after) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some label) before) (originalRankedCfg h next after) 1 :=
  ⟨⟨1,congrArg some transition⟩,le_rfl⟩

private def originalRankedInspect (h : ℕ) (reply : SteinerForestOriginalRankedDrawReply) (saved : List OriginalRankedSymbol) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some .inspect) [(17,originalRankedReplyWord reply),(36,saved)])
      (originalRankedCfg h (some (originalRankedReplyExit reply)) [(17,originalRankedReplyWord reply),(36,saved)]) 1 := by
  cases reply <;> refine originalRankedTick h .inspect _ _ _ ?_
  all_goals apply congrArg (TM2.Cfg.mk _ originalRankedInitial)
  all_goals funext slot; fin_cases slot <;> rfl

private def originalRankedDiscard (h : ℕ) (addr reply : List OriginalRankedSymbol) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some .discard) [(17,reply),(36,addr)])
      (originalRankedCfg h (some (.move .saveFailure)) [(17,reply)]) (addr.length+1) := by
  induction addr with
  | nil =>
    refine originalRankedTick h .discard _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (OriginalRankedLabel.move .saveFailure)) originalRankedInitial)
    funext slot; fin_cases slot <;> rfl
  | cons a rest ih =>
    have tick : OriginalRankedRun (h := h) (originalRankedCfg h (some .discard) [(17,reply),(36,a::rest)])
        (originalRankedCfg h (some .discard) [(17,reply),(36,rest)]) 1 := by
      refine originalRankedTick h .discard _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some OriginalRankedLabel.discard) originalRankedInitial)
      funext slot; fin_cases slot <;> rfl
    simpa only [List.length_cons,Nat.add_comm 1] using originalRankedThen tick ih

private def originalRankedFailure (h : ℕ) (addr reply : List OriginalRankedSymbol) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some .discard) [(17,reply),(36,addr)])
      (originalRankedCfg h none [(0,reply)]) (addr.length+2*reply.length+3) := by
  let start : List (Fin 39 × List OriginalRankedSymbol) := [(17,reply)]
  let saved : List (Fin 39 × List OriginalRankedSymbol) := [(37,reply.reverse)]
  let final : List (Fin 39 × List OriginalRankedSymbol) := [(0,reply)]
  have drop := originalRankedDiscard h addr reply
  have save := originalRankedMoveAll h .saveFailure reply start saved rfl rfl (by
    change Function.update (Function.update (originalRankedTapes start) 37 ([]++reply.reverse++[])) 17 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl)
  have emit := originalRankedMoveAll h .emitFailure reply.reverse saved final rfl rfl (by
    change Function.update (Function.update (originalRankedTapes saved) 0 ([]++reply.reverse.reverse++[])) 37 [] = _
    simp only [List.nil_append,List.append_nil,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl)
  have run := originalRankedThen (originalRankedThen drop save) emit
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private def originalRankedRecoverAddress (h : ℕ) (addr reply : List OriginalRankedSymbol) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .saveReply)) [(17,reply),(36,addr.reverse)])
      (originalRankedCfg h (some originalRankedAddressLabel) [(5,addr),(37,reply.reverse)]) (addr.length+reply.length+2) := by
  let start : List (Fin 39 × List OriginalRankedSymbol) := [(17,reply),(36,addr.reverse)]
  let saved : List (Fin 39 × List OriginalRankedSymbol) := [(36,addr.reverse),(37,reply.reverse)]
  let ready : List (Fin 39 × List OriginalRankedSymbol) := [(5,addr),(37,reply.reverse)]
  have save := originalRankedMoveAll h .saveReply reply start saved rfl rfl (by
    change Function.update (Function.update (originalRankedTapes start) 37 ([]++reply.reverse++[])) 17 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl)
  have feed := originalRankedMoveAll h .feedAddress addr.reverse saved ready rfl rfl (by
    change Function.update (Function.update (originalRankedTapes saved) 5 ([]++addr.reverse.reverse++[])) 36 [] = _
    simp only [List.nil_append,List.append_nil,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl)
  have run := originalRankedThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private noncomputable def originalRankedRunAddress (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates)
    (reply : List OriginalRankedSymbol) :
    let raw := encodeSteinerUnaryForestOriginalCopiedAddress graph coords
    let out := steinerUnaryForestOriginalCopiedAddressAnswer h graph coords
    OriginalRankedRun (h := h) (originalRankedCfg h (some originalRankedAddressLabel) [(5,raw.map originalRankedAddressWire),(37,reply)])
      (originalRankedCfg h (some (.move .saveWidth)) [(0,out.map originalRankedAddressWire),(37,reply)])
      ((steinerUnaryForestOriginalCopiedAddressClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalCopiedAddress graph coords
  let out := steinerUnaryForestOriginalCopiedAddressAnswer h graph coords
  let extra := originalRankedTapes [(37,reply)]
  let returned := OriginalRankedLabel.move .saveWidth
  have spare (slot : Fin 28) : extra (originalRankedAddressSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedAddressSlots originalRankedAddressTag returned extra spare
    (initList (OriginalRankedAddress h) raw) 5 raw originalRankedAddressLabel originalRankedInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedAddressSlots originalRankedAddressTag returned extra spare
    (haltList (OriginalRankedAddress h) out) 0 out returned originalRankedInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalRankedAddress h) raw (some out) ((steinerUnaryForestOriginalCopiedAddressClock h).eval raw.length) :=
    steinerUnaryForestOriginalCopiedAddressMachine_run h graph coords
  have run := StackIndexEmbedding.mountedReturn_run originalRankedAddressSlots originalRankedAddressTag returned extra
    (base := (OriginalRankedAddress h).m) (host := originalRankedProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def originalRankedHeader (width tier : ℕ) : List OriginalRankedSymbol :=
  originalRankedTallies width++originalRankedControlSep::(originalRankedTallies tier++[originalRankedControlSep])

private theorem originalRankedHeaderWire (width tier : ℕ) :
    (steinerForestOriginalCopiedAddressControls width tier).map originalRankedAddressWire = originalRankedHeader width tier := by
  let token : SteinerSeedLowCellLookupSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
  change (List.replicate width token++Sum.inl ()::(List.replicate tier token++[Sum.inl ()])).map originalRankedAddressWire = _
  simp only [List.map_append,List.map_cons,List.map_replicate,List.map_nil]
  rfl

private theorem originalRankedTallyReverse (n : ℕ) : (originalRankedTallies n).reverse = originalRankedTallies n := by
  simp only [originalRankedTallies,List.reverse_replicate]

private def originalRankedSaveHeader (h width tier : ℕ) (rows reply : List OriginalRankedSymbol) :
    let head := originalRankedHeader width tier
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .saveWidth)) [(0,head++rows),(37,reply)])
      (originalRankedCfg h (some (.move .savePairs)) [(0,rows),(36,head.reverse),(37,reply)]) head.length := by
  let w := originalRankedTallies width
  let t := originalRankedTallies tier
  let head := originalRankedHeader width tier
  let start : List (Fin 39 × List OriginalRankedSymbol) := [(0,w++originalRankedControlSep::(t++originalRankedControlSep::rows)),(37,reply)]
  let saved : List (Fin 39 × List OriginalRankedSymbol) := [(0,t++originalRankedControlSep::rows),(36,originalRankedControlSep::w),(37,reply)]
  let ready : List (Fin 39 × List OriginalRankedSymbol) := [(0,rows),(36,originalRankedControlSep::t++originalRankedControlSep::w),(37,reply)]
  have clean (k : ℕ) : originalRankedControlSep ∉ originalRankedTallies k := by
    intro mem
    have neq : originalRankedControlSep = originalRankedTally := List.eq_of_mem_replicate mem
    cases neq
  have prepare := originalRankedSplit h .saveWidth w (t++originalRankedControlSep::rows) originalRankedControlSep start saved rfl (clean width) rfl (by
    change Function.update (Function.update (originalRankedTapes start) 36 ([originalRankedControlSep]++w.reverse++[])) 0
      (t++originalRankedControlSep::rows) = _
    simp only [List.append_nil,List.singleton_append,show w.reverse = w from originalRankedTallyReverse width]
    funext slot; fin_cases slot <;> rfl)
  have keep := originalRankedSplit h .saveTier t rows originalRankedControlSep saved ready rfl (clean tier) rfl (by
    change Function.update (Function.update (originalRankedTapes saved) 36 ([originalRankedControlSep]++t.reverse++originalRankedControlSep::w)) 0 rows = _
    simp only [List.singleton_append,show t.reverse = t from originalRankedTallyReverse tier]
    funext slot; fin_cases slot <;> rfl)
  have run := originalRankedThen prepare keep
  have input : head++rows = w++originalRankedControlSep::(t++originalRankedControlSep::rows) := by
    simp only [head,w,t,originalRankedHeader,List.append_assoc,List.cons_append,List.nil_append]
  have reversed : head.reverse = originalRankedControlSep::t++originalRankedControlSep::w := by
    simp only [head,w,t,originalRankedHeader,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      originalRankedTallyReverse,List.append_assoc,List.cons_append]
  change OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .saveWidth)) [(0,_),(37,reply)])
    (originalRankedCfg h (some (.move .savePairs)) [(0,rows),(36,_),(37,reply)]) _ at run
  rw [← input,← reversed] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change w.length+1+(t.length+1) ≤ head.length
  simp only [head,w,t,originalRankedHeader,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem originalRankedRowsWire (pairs : List (ℕ × ℕ)) :
    (originalRankedRows pairs).map originalRankedAddressWire = (encodeSteinerUnaryForestCopiedRankRows pairs).map originalRankedRank := by
  simp only [originalRankedRows,List.map_map]
  apply List.map_congr_left
  intro word _
  rcases word with mark | bits <;> rfl

private theorem originalRankedJoinInput (packet : SteinerForestRankedDrawJoinInput) :
    (encodeSteinerUnaryForestRankedDrawJoin packet).map Sum.inl =
      (originalRankedRows packet.pairs).map originalRankedAddressWire++originalRankedJoinSep::originalRankedReplyWord (.words packet) := by
  rw [originalRankedRowsWire]
  change ((encodeSteinerUnaryForestCopiedRankRows packet.pairs).map (fun token => Sum.inr (Sum.inl token))++Sum.inl ()::
    (steinerForestSeedReplyFrame (.words packet.root packet.draws packet.suffix)).map (fun token => Sum.inr (Sum.inr token))).map Sum.inl = _
  simp only [List.map_append,List.map_cons,List.map_map]
  rfl

private def originalRankedPrepareJoin (h : ℕ) (rows reply control : List OriginalRankedSymbol) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .savePairs)) [(0,rows),(36,control),(37,reply.reverse)])
      (originalRankedCfg h (some originalRankedJoinLabel) [(0,rows++originalRankedJoinSep::reply),(36,control)]) (2*rows.length+reply.length+3) := by
  let start : List (Fin 39 × List OriginalRankedSymbol) := [(0,rows),(36,control),(37,reply.reverse)]
  let saved : List (Fin 39 × List OriginalRankedSymbol) := [(36,control),(37,reply.reverse),(38,rows.reverse)]
  let payload : List (Fin 39 × List OriginalRankedSymbol) := [(0,originalRankedJoinSep::reply),(36,control),(38,rows.reverse)]
  let joined : List (Fin 39 × List OriginalRankedSymbol) := [(0,rows++originalRankedJoinSep::reply),(36,control)]
  have save := originalRankedMoveAll h .savePairs rows start saved rfl rfl (by
    change Function.update (Function.update (originalRankedTapes start) 38 ([]++rows.reverse++[])) 0 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl)
  have replyRun := originalRankedMoveAll h .feedReply reply.reverse saved payload rfl rfl (by
    change Function.update (Function.update (originalRankedTapes saved) 0 ([originalRankedJoinSep]++reply.reverse.reverse++[])) 37 [] = _
    simp only [List.reverse_reverse,List.append_nil,List.singleton_append]
    funext slot; fin_cases slot <;> rfl)
  have feed := originalRankedMoveAll h .feedPairs rows.reverse payload joined rfl rfl (by
    change Function.update (Function.update (originalRankedTapes payload) 0 ([]++rows.reverse.reverse++originalRankedJoinSep::reply)) 38 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl)
  have run := originalRankedThen (originalRankedThen save replyRun) feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private noncomputable def originalRankedRunJoin (h : ℕ) (packet : SteinerForestRankedDrawJoinInput) (control : List OriginalRankedSymbol) :
    let raw := encodeSteinerUnaryForestRankedDrawJoin packet
    let out := steinerUnaryForestRankedDrawJoinAnswer packet
    OriginalRankedRun (h := h) (originalRankedCfg h (some originalRankedJoinLabel) [(0,raw.map Sum.inl),(36,control)])
      (originalRankedCfg h (some (.move .emitControls)) [(0,out.map Sum.inl),(36,control)]) (steinerUnaryForestRankedDrawJoinClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestRankedDrawJoin packet
  let out := steinerUnaryForestRankedDrawJoinAnswer packet
  let extra := originalRankedTapes [(36,control)]
  let returned := OriginalRankedLabel.move .emitControls
  have spare (slot : Fin 4) : extra (originalRankedJoinSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedJoinSlots originalRankedJoinTag returned extra spare
    (initList OriginalRankedJoin raw) 0 raw originalRankedJoinLabel originalRankedInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedJoinSlots originalRankedJoinTag returned extra spare
    (haltList OriginalRankedJoin out) 0 out returned originalRankedInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalRankedJoin raw (some out) (steinerUnaryForestRankedDrawJoinClock.eval raw.length) :=
    steinerUnaryForestRankedDrawJoinMachine_run packet
  have run := StackIndexEmbedding.mountedReturn_run originalRankedJoinSlots originalRankedJoinTag returned extra
    (base := OriginalRankedJoin.m) (host := originalRankedProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def originalRankedEmitControls (h : ℕ) (ctrl out : List OriginalRankedSymbol) :
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .emitControls)) [(0,out),(36,ctrl.reverse)])
      (originalRankedCfg h none [(0,ctrl++out)]) (ctrl.length+1) := by
  have run := originalRankedMoveAll h .emitControls ctrl.reverse [(0,out),(36,ctrl.reverse)] [(0,ctrl++out)] rfl rfl (by
    change Function.update (Function.update (originalRankedTapes [(0,out),(36,ctrl.reverse)]) 0 ([]++ctrl.reverse.reverse++out)) 36 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl)
  simpa only [List.length_reverse,show (originalRankedMove .emitControls).after = none from rfl] using run

private noncomputable def originalRankedSuccess (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (packet : SteinerForestRankedDrawJoinInput)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords (.words packet)) :
    let addr := originalRankedAddressInput graph coords
    let reply := originalRankedReplyWord (.words packet)
    let ctrl := (originalRankedControl h graph coords).map originalRankedAddressWire
    let rows := (originalRankedRows packet.pairs).map originalRankedAddressWire
    let joinInput := encodeSteinerUnaryForestRankedDrawJoin packet
    let result := steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)
    OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .saveReply)) [(17,reply),(36,addr.reverse)])
      (originalRankedCfg h none [(0,result)]) (addr.length+2*reply.length+2*(ctrl.length+rows.length)+6+
        (steinerUnaryForestOriginalCopiedAddressClock h).eval addr.length+steinerUnaryForestRankedDrawJoinClock.eval joinInput.length) := by
  let raw := encodeSteinerUnaryForestOriginalCopiedAddress graph coords
  let addr := originalRankedAddressInput graph coords
  let reply := originalRankedReplyWord (.words packet)
  let ctrl := (originalRankedControl h graph coords).map originalRankedAddressWire
  let rows := (originalRankedRows packet.pairs).map originalRankedAddressWire
  let out := (steinerUnaryForestRankedDrawJoinAnswer packet).map (Sum.inl : SteinerForestRankedDrawJoinSymbol → OriginalRankedSymbol)
  let joinInput := encodeSteinerUnaryForestRankedDrawJoin packet
  have prepare := originalRankedRecoverAddress h addr reply
  have scan := originalRankedRunAddress h graph coords reply.reverse
  have pair : (steinerUnaryForestOriginalCopiedAddressAnswer h graph coords).map originalRankedAddressWire = ctrl++rows := by
    rw [show steinerUnaryForestOriginalCopiedAddressAnswer h graph coords = originalRankedControl h graph coords++originalRankedRows packet.pairs from valid.addresses]
    exact List.map_append
  change OriginalRankedRun (h := h) (originalRankedCfg h (some originalRankedAddressLabel) [(5,addr),(37,reply.reverse)])
    (originalRankedCfg h (some (.move .saveWidth)) [(0,(steinerUnaryForestOriginalCopiedAddressAnswer h graph coords).map originalRankedAddressWire),(37,reply.reverse)]) _ at scan
  rw [pair] at scan
  have control : ctrl = originalRankedHeader ((forestScale graph.toFinset h).log2+1) coords.tier := originalRankedHeaderWire _ _
  have save := originalRankedSaveHeader h ((forestScale graph.toFinset h).log2+1) coords.tier rows reply.reverse
  rw [← control] at save
  have frame := originalRankedPrepareJoin h rows reply ctrl.reverse
  rw [← show joinInput.map Sum.inl = rows++originalRankedJoinSep::reply from originalRankedJoinInput packet] at frame
  have join := originalRankedRunJoin h packet ctrl.reverse
  have emit := originalRankedEmitControls h ctrl out
  have run := originalRankedThen (originalRankedThen (originalRankedThen (originalRankedThen (originalRankedThen prepare scan) save) frame) join) emit
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have sameLength : raw.length = addr.length := (List.length_map originalRankedAddressWire).symm
  change addr.length+reply.length+2+(steinerUnaryForestOriginalCopiedAddressClock h).eval raw.length+ctrl.length+
    (2*rows.length+reply.length+3)+steinerUnaryForestRankedDrawJoinClock.eval joinInput.length+(ctrl.length+1) ≤
      addr.length+2*reply.length+2*(ctrl.length+rows.length)+6+(steinerUnaryForestOriginalCopiedAddressClock h).eval addr.length+
        steinerUnaryForestRankedDrawJoinClock.eval joinInput.length
  rw [sameLength]
  omega

private theorem originalRankedPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b smaller
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left smaller _))

private theorem originalRankedInputLength {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length =
      (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length+(encodeSteinerUnaryForestOriginalSeedReply graph tape coords).length+1 := by
  simp only [encodeSteinerUnaryForestOriginalRankedDraw,List.length_append,List.length_cons,List.length_map]
  omega

private theorem originalRankedAddressInput_length_le {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length ≤ (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length := by
  rw [originalRankedInputLength]
  omega

private theorem originalRankedSeedInput_length_le {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalSeedReply graph tape coords).length ≤ (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length := by
  rw [originalRankedInputLength]
  omega

private theorem originalRankedReplyLength_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    (originalRankedReplyWord reply).length ≤
      (steinerUnaryForestOriginalSeedReplyFrame h).eval (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length := by
  simp only [originalRankedReplyWord,List.length_map]
  exact (steinerUnaryForestOriginalSeedReplyFrame_length_le h graph tape coords reply.seedReply valid.seed).trans
    (originalRankedPolyMono _ (originalRankedSeedInput_length_le graph tape coords))

private theorem originalRankedAddressLength_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (packet : SteinerForestRankedDrawJoinInput)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords (.words packet)) :
    ((originalRankedControl h graph coords).map originalRankedAddressWire).length+
      ((originalRankedRows packet.pairs).map originalRankedAddressWire).length ≤
      (steinerUnaryForestOriginalCopiedAddressFrame h).eval (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length := by
  have address := (steinerUnaryForestOriginalCopiedAddressAnswer_length_le h graph coords).trans
    (originalRankedPolyMono (steinerUnaryForestOriginalCopiedAddressFrame h) (originalRankedAddressInput_length_le graph tape coords))
  have source : steinerUnaryForestOriginalCopiedAddressAnswer h graph coords = originalRankedControl h graph coords++originalRankedRows packet.pairs := valid.addresses
  rw [source,List.length_append] at address
  simpa only [List.length_map] using address

private noncomputable def originalRankedJoinFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalSeedReplyFrame h+steinerUnaryForestOriginalCopiedAddressFrame h+Polynomial.C 1

private theorem originalRankedJoinLength_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (packet : SteinerForestRankedDrawJoinInput)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords (.words packet)) :
    (encodeSteinerUnaryForestRankedDrawJoin packet).length ≤
      (originalRankedJoinFrame h).eval (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length := by
  have wire := congrArg List.length (originalRankedJoinInput packet)
  simp only [List.length_map,List.length_append,List.length_cons] at wire
  have reply := originalRankedReplyLength_le h graph tape coords (.words packet) valid
  have copied := originalRankedAddressLength_le h graph tape coords packet valid
  simp only [List.length_map] at copied
  simp only [originalRankedJoinFrame,Polynomial.eval_add,Polynomial.eval_C]
  omega

/-- The original reader and address scan take polynomial time, followed by a linear join. -/
noncomputable def steinerUnaryForestOriginalRankedDrawClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalSeedReplyClock h+steinerUnaryForestOriginalCopiedAddressClock h+
    steinerUnaryForestRankedDrawJoinClock.comp (originalRankedJoinFrame h)+
    Polynomial.C 2*(Polynomial.X+steinerUnaryForestOriginalSeedReplyFrame h+steinerUnaryForestOriginalCopiedAddressFrame h)+Polynomial.C 8

/-- The native program executes the two original views and returns the joined draws or the exact exhaustion response. -/
noncomputable def steinerUnaryForestOriginalRankedDrawMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    let raw := encodeSteinerUnaryForestOriginalRankedDraw graph tape coords
    let out := steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply
    TM2OutputsInTime (steinerUnaryForestOriginalRankedDrawMachine h) raw (some out)
      ((steinerUnaryForestOriginalRankedDrawClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalRankedDraw graph tape coords
  let X := raw.length
  let out := steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply
  let addr := originalRankedAddressInput graph coords
  let framed := originalRankedReplyWord reply
  let seedRaw := encodeSteinerUnaryForestOriginalSeedReply graph tape coords
  have prepare := originalRankedPrepare h graph tape coords
  have read := originalRankedRead h graph tape coords reply valid addr.reverse
  have inspected := originalRankedInspect h reply addr.reverse
  have first := originalRankedThen (originalRankedThen prepare read) inspected
  have addrSize : addr.length = (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length := List.length_map originalRankedAddressWire
  have addrFits : addr.length ≤ X := addrSize ▸ originalRankedAddressInput_length_le graph tape coords
  have seedTime : (steinerUnaryForestOriginalSeedReplyClock h).eval seedRaw.length ≤ (steinerUnaryForestOriginalSeedReplyClock h).eval X :=
    originalRankedPolyMono _ (originalRankedSeedInput_length_le graph tape coords)
  have addrTime : (steinerUnaryForestOriginalCopiedAddressClock h).eval addr.length ≤ (steinerUnaryForestOriginalCopiedAddressClock h).eval X :=
    originalRankedPolyMono _ addrFits
  have framedFits : framed.length ≤ (steinerUnaryForestOriginalSeedReplyFrame h).eval X := originalRankedReplyLength_le h graph tape coords reply valid
  have complete : OriginalRankedRun (h := h) (originalRankedCfg h (some (.move .saveAddress)) [(32,raw)]) (originalRankedCfg h none [(0,out)])
      ((steinerUnaryForestOriginalRankedDrawClock h).eval X) := by
    cases reply
    case words packet =>
      let ctrl := (originalRankedControl h graph coords).map originalRankedAddressWire
      let rows := (originalRankedRows packet.pairs).map originalRankedAddressWire
      let joinInput := encodeSteinerUnaryForestRankedDrawJoin packet
      have done := originalRankedSuccess h graph tape coords packet valid
      have run := originalRankedThen first done
      have copiedFits : ctrl.length+rows.length ≤ (steinerUnaryForestOriginalCopiedAddressFrame h).eval X :=
        originalRankedAddressLength_le h graph tape coords packet valid
      have joinTime : steinerUnaryForestRankedDrawJoinClock.eval joinInput.length ≤ steinerUnaryForestRankedDrawJoinClock.eval ((originalRankedJoinFrame h).eval X) :=
        originalRankedPolyMono _ (originalRankedJoinLength_le h graph tape coords packet valid)
      refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
      change addr.length+1+(steinerUnaryForestOriginalSeedReplyClock h).eval seedRaw.length+1+
        (addr.length+2*framed.length+2*(ctrl.length+rows.length)+6+(steinerUnaryForestOriginalCopiedAddressClock h).eval addr.length+
          steinerUnaryForestRankedDrawJoinClock.eval joinInput.length) ≤ _
      simp only [steinerUnaryForestOriginalRankedDrawClock,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      omega
    all_goals
      have fail := originalRankedFailure h addr.reverse framed
      have run := originalRankedThen first fail
      refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
      change addr.length+1+(steinerUnaryForestOriginalSeedReplyClock h).eval seedRaw.length+1+(addr.reverse.length+2*framed.length+3) ≤ _
      simp only [List.length_reverse,steinerUnaryForestOriginalRankedDrawClock,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,Polynomial.eval_X]
      omega
  have init : originalRankedCfg h (some (.move .saveAddress)) [(32,raw)] = initList (steinerUnaryForestOriginalRankedDrawMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some (OriginalRankedLabel.move .saveAddress)) originalRankedInitial)
    funext slot; fin_cases slot <;> rfl
  have halt : originalRankedCfg h none [(0,out)] = haltList (steinerUnaryForestOriginalRankedDrawMachine h) out := by
    apply congrArg (TM2.Cfg.mk none originalRankedInitial)
    funext slot; fin_cases slot <;> rfl
  rw [init,halt] at complete
  exact complete

/-- The original decoder and copied forest determine an exact reply at every canonical leg. -/
noncomputable def steinerForestOriginalRankedDrawReply (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) : SteinerForestOriginalRankedDrawReply :=
  (steinerForestOriginalRankedDrawCorrespondence_original h graph tape trial root tier side node).choose

/-- The polynomial run requires only the two raw views of the original input at each canonical leg. -/
noncomputable def steinerUnaryForestOriginalRankedDrawMachine_run_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let coords : SteinerForestSeedLegCoordinates := ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
    let raw := encodeSteinerUnaryForestOriginalRankedDraw graph tape coords
    let out := steinerUnaryForestOriginalRankedDrawAnswer h graph coords (steinerForestOriginalRankedDrawReply h graph tape trial root tier side node)
    TM2OutputsInTime (steinerUnaryForestOriginalRankedDrawMachine h) raw (some out)
      ((steinerUnaryForestOriginalRankedDrawClock h).eval raw.length) :=
  steinerUnaryForestOriginalRankedDrawMachine_run h graph tape _ _
    (steinerForestOriginalRankedDrawCorrespondence_original h graph tape trial root tier side node).choose_spec

noncomputable def steinerUnaryForestOriginalRankedDrawFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCopiedAddressFrame h+originalRankedJoinFrame h

theorem steinerUnaryForestOriginalRankedDrawAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    (steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply).length ≤
      (steinerUnaryForestOriginalRankedDrawFrame h).eval (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length := by
  have replyFits := originalRankedReplyLength_le h graph tape coords reply valid
  cases reply
  case words packet =>
    have control := originalRankedAddressLength_le h graph tape coords packet valid
    have joined := (steinerUnaryForestRankedDrawJoinAnswer_length_le packet).trans (originalRankedJoinLength_le h graph tape coords packet valid)
    simp only [steinerUnaryForestOriginalRankedDrawAnswer,List.length_append,List.length_map] at control ⊢
    simp only [steinerUnaryForestOriginalRankedDrawFrame,Polynomial.eval_add]
    omega
  all_goals
    simp only [originalRankedReplyWord,SteinerForestOriginalRankedDrawReply.seedReply] at replyFits
    simp only [steinerUnaryForestOriginalRankedDrawAnswer,steinerUnaryForestOriginalRankedDrawFrame,originalRankedJoinFrame,
      Polynomial.eval_add,Polynomial.eval_C]
    omega

end OnlineReachabilityPreservers
