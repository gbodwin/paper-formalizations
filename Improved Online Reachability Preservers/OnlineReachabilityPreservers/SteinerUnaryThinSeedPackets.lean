import OnlineReachabilityPreservers.SteinerUnaryThinSeedArcPairs
import OnlineReachabilityPreservers.SteinerUnaryThinSeedRanks

/-! Feed the raw fair bits to the native worker and form the rounding sample packets. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinSeedPacketRanks := steinerUnaryThinSeedRanksMachine
private abbrev ThinSeedPacketPairs := steinerUnaryThinSeedArcPairsMachine
private abbrev ThinSeedPacketPort := Fin 26
private abbrev ThinSeedPacketSeedWord := List SteinerSeedWordsSymbol
private abbrev ThinSeedPacketGraph := List SteinerGraphSeedStartSymbol

/-- The prepared graph words share an alphabet with tagged raw seed symbols. -/
abbrev SteinerThinSeedPacketSymbol := SteinerGraphSeedStartSymbol ⊕ Bool

private abbrev ThinSeedPacketWord := List SteinerThinSeedPacketSymbol

private instance : Fintype ThinSeedPacketRanks.Λ := ThinSeedPacketRanks.ΛFin
private instance : Fintype ThinSeedPacketRanks.σ := ThinSeedPacketRanks.σFin
private instance : Fintype ThinSeedPacketPairs.Λ := ThinSeedPacketPairs.ΛFin

private inductive ThinSeedPacketLabel where
  | decode (state : ThinSeedPacketRanks.Λ)
  | inspect
  | pair (state : ThinSeedPacketPairs.Λ)
  | finish
  deriving Fintype

private abbrev ThinSeedPacketRegister :=
  ThinSeedPacketRanks.σ × Option SteinerGraphSeedStartSymbol × Option SteinerThinSeedPacketSymbol
private abbrev ThinSeedPacketCode := StackMachineTag.Program ThinSeedPacketPort SteinerThinSeedPacketSymbol
  ThinSeedPacketLabel ThinSeedPacketRegister

private def thinSeedPacketInitial : ThinSeedPacketRegister := (ThinSeedPacketRanks.initialState,none,none)
private def thinSeedPacketRankSlots : Fin 24 ↪ ThinSeedPacketPort := Fin.castAddEmb 2
private def thinSeedPacketPairSlots : Fin 4 ↪ ThinSeedPacketPort := ⟨![24,18,0,25],by decide⟩
private def thinSeedPacketPairEntry : ThinSeedPacketLabel := .pair ThinSeedPacketPairs.main

/-- Rank data already use exactly the symbols expected by the pairing worker. -/
def steinerThinSeedPacketWordSymbol : SteinerSeedWordsSymbol → SteinerThinSeedPacketSymbol
  | Sum.inl tag => Sum.inr tag
  | Sum.inr value => Sum.inl (steinerGraphSeedWordSymbol value)

private def thinSeedPacketRead : SteinerThinSeedPacketSymbol → Option SteinerSeedWordsSymbol
  | Sum.inr tag => some (Sum.inl tag)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr word))) => some (Sum.inr word)
  | _ => none

private def thinSeedPacketRankTag :
    StackMachineTag SteinerSeedWordsSymbol SteinerThinSeedPacketSymbol ThinSeedPacketRanks.Λ ThinSeedPacketLabel
      ThinSeedPacketRanks.σ ThinSeedPacketRegister where
  writeSymbol := steinerThinSeedPacketWordSymbol
  readSymbol := thinSeedPacketRead
  writeRegister := fun state => (state,none,none)
  readRegister := Prod.fst
  writeLabel := .decode
  read_written_symbol mark := by cases mark <;> rfl
  read_written_register _ := rfl

private def thinSeedPacketPairTag :
    StackMachineTag SteinerGraphSeedStartSymbol SteinerThinSeedPacketSymbol ThinSeedPacketPairs.Λ ThinSeedPacketLabel
      (Option SteinerGraphSeedStartSymbol) ThinSeedPacketRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun value => (ThinSeedPacketRanks.initialState,value,none)
  readRegister := fun record => record.2.1
  writeLabel := .pair
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinSeedPacketProgram : ThinSeedPacketLabel → ThinSeedPacketCode
  | .decode state => StackIndexEmbedding.statement thinSeedPacketRankSlots
      (thinSeedPacketRankTag.returningStatement .inspect (ThinSeedPacketRanks.m state))
  | .inspect => peek 16 (fun _ word => (ThinSeedPacketRanks.initialState,none,word)) <|
      branch (fun r => r.2.2.isSome)
        (load (fun _ => thinSeedPacketInitial) (goto (fun _ => thinSeedPacketPairEntry)))
        (load (fun _ => thinSeedPacketInitial) halt)
  | .pair state => StackIndexEmbedding.statement thinSeedPacketPairSlots
      (thinSeedPacketPairTag.returningStatement .finish (ThinSeedPacketPairs.m state))
  | .finish => halt

/-- Decode the seed and transfer its live ranks to the exact arc record stream. -/
abbrev steinerUnaryThinSeedPacketsMachine : FinTM2 where
  K := ThinSeedPacketPort
  k₀ := 16
  k₁ := 25
  Γ _ := SteinerThinSeedPacketSymbol
  Λ := ThinSeedPacketLabel
  σ := ThinSeedPacketRegister
  main := .decode ThinSeedPacketRanks.main
  initialState := thinSeedPacketInitial
  m := thinSeedPacketProgram

private abbrev ThinSeedPacketHost := steinerUnaryThinSeedPacketsMachine
private abbrev ThinSeedPacketRun (first last : ThinSeedPacketHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinSeedPacketHost.step first (some last) time

private def thinSeedPacketTapes (low : Fin 24 → ThinSeedPacketSeedWord) (keys archive : ThinSeedPacketGraph)
    (port : ThinSeedPacketPort) : ThinSeedPacketWord :=
  Fin.addCases (m := 24) (n := 2) (motive := fun _ => ThinSeedPacketWord)
    (fun i => (low i).map steinerThinSeedPacketWordSymbol) ![keys.map Sum.inl,archive.map Sum.inl] port

private def thinSeedPacketCfg (phase : Option ThinSeedPacketLabel) (low : Fin 24 → ThinSeedPacketSeedWord)
    (keys archive : ThinSeedPacketGraph) : ThinSeedPacketHost.Cfg :=
  ⟨phase,thinSeedPacketInitial,thinSeedPacketTapes low keys archive⟩

private def thinSeedPacketPhase (phase : Option ThinSeedPacketLabel) (m width : ℕ)
    (unread ranks : ThinSeedPacketSeedWord) (keys archive : ThinSeedPacketGraph) : ThinSeedPacketHost.Cfg :=
  thinSeedPacketCfg phase (steinerUnaryThinSeedRanksHalted m width unread ranks).stk keys archive

def steinerUnaryThinSeedPacketsStart (m : ℕ) (bits : List Bool) (keys archive : ThinSeedPacketGraph) : ThinSeedPacketHost.Cfg :=
  thinSeedPacketCfg (some ThinSeedPacketHost.main) (steinerUnaryThinSeedRanksStart m bits []).stk keys archive

def steinerUnaryThinSeedPacketsHalted (m width : ℕ) (unread : ThinSeedPacketSeedWord)
    (keys archive : ThinSeedPacketGraph) : ThinSeedPacketHost.Cfg :=
  thinSeedPacketPhase none m width unread [] keys archive

private theorem thinSeedPacketRankTapes (low : Fin 24 → ThinSeedPacketSeedWord) (keys archive : ThinSeedPacketGraph) :
    StackIndexEmbedding.tapesAt thinSeedPacketRankSlots (fun i => (low i).map steinerThinSeedPacketWordSymbol)
      (thinSeedPacketTapes (fun _ => []) keys archive) = thinSeedPacketTapes low keys archive := by
  funext port
  refine Fin.addCases (m := 24) (n := 2) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinSeedPacketRankSlots _ _ (thinSeedPacketRankSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinSeedPacketTapes,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinSeedPacketTapes,Fin.addCases_right]
    · intro i same
      have values := congrArg (fun k : Fin 26 => k.val) same
      change i.val=24+j.val at values
      omega

private def thinSeedPacketTallies (m : ℕ) : ThinSeedPacketWord :=
  List.replicate m (Sum.inl (steinerGraphSeedWordSymbol (some true)))

private theorem thinSeedPacketChart (m width : ℕ) (unread ranks : ThinSeedPacketSeedWord)
    (keys archive : ThinSeedPacketGraph) :
    thinSeedPacketTapes (steinerUnaryThinSeedRanksHalted m width unread ranks).stk keys archive = fun port =>
      if port=14 then thinSeedPacketTallies m else if port=16 then unread.map steinerThinSeedPacketWordSymbol
      else if port=18 then ranks.map steinerThinSeedPacketWordSymbol else if port=23 then thinSeedPacketTallies width
      else if port=24 then keys.map Sum.inl else if port=25 then archive.map Sum.inl else [] := by
  rw [steinerUnaryThinSeedRanksHalted_tapes]
  funext port
  fin_cases port <;> try rfl
  all_goals change (List.replicate _ _).map steinerThinSeedPacketWordSymbol = _
  all_goals rw [List.map_replicate]
  all_goals rfl

/-- The native return frame exposes the preserved count, width and input suffix and the completed service archive. -/
theorem steinerUnaryThinSeedPacketsHalted_tapes (m width : ℕ) (unread : ThinSeedPacketSeedWord)
    (keys archive : ThinSeedPacketGraph) :
    (steinerUnaryThinSeedPacketsHalted m width unread keys archive).stk = fun port =>
      if port=14 then thinSeedPacketTallies m else if port=16 then unread.map steinerThinSeedPacketWordSymbol
      else if port=23 then thinSeedPacketTallies width
      else if port=24 then keys.map Sum.inl else if port=25 then archive.map Sum.inl else [] := by
  change thinSeedPacketTapes (steinerUnaryThinSeedRanksHalted m width unread []).stk keys archive = _
  rw [thinSeedPacketChart]
  funext port
  fin_cases port <;> rfl

private theorem thinSeedPacketSlotsChart (m width : ℕ) (unread ranks : ThinSeedPacketSeedWord)
    (keys stored archive : ThinSeedPacketGraph)
    (rankEncoding : ranks.map steinerThinSeedPacketWordSymbol = stored.map Sum.inl) :
    StackIndexEmbedding.tapesAt thinSeedPacketPairSlots
      (fun i => ((![keys,stored,[],archive] : Fin 4 → ThinSeedPacketGraph) i).map Sum.inl)
      (thinSeedPacketTapes (steinerUnaryThinSeedRanksHalted m width unread []).stk [] []) =
      thinSeedPacketTapes (steinerUnaryThinSeedRanksHalted m width unread ranks).stk keys archive := by
  funext port
  by_cases live : ∃ i, thinSeedPacketPairSlots i=port
  · obtain ⟨i,rfl⟩ := live
    rw [StackIndexEmbedding.tapesAt_image,thinSeedPacketChart]
    fin_cases i <;> try rfl
    exact rankEncoding.symm
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => live ⟨i,equal⟩)]
    have noKeys : port≠24 := fun same => live ⟨0,same.symm⟩
    have noRank : port≠18 := fun same => live ⟨1,same.symm⟩
    have noArchive : port≠25 := fun same => live ⟨3,same.symm⟩
    simp only [thinSeedPacketChart,noKeys,noRank,noArchive,ite_false]

private theorem thinSeedPacketPairStart_tapes (keys stored archive : ThinSeedPacketGraph) :
    (steinerUnaryThinSeedArcPairsStart keys stored archive).stk = ![keys,stored,[],archive] := by
  funext i
  fin_cases i <;> rfl

private theorem thinSeedPacketPairHalted_tapes (archive : ThinSeedPacketGraph) :
    (steinerUnaryThinSeedArcPairsHalted archive).stk = ![[],[],[],archive] := by
  funext i
  fin_cases i <;> rfl

private theorem thinSeedPacketRankWords (ranks : List ℕ) :
    (encodeSteinerThinSeedRanks ranks).map steinerThinSeedPacketWordSymbol =
      (encodeSteinerThinSeedArcPairWords (ranks.map Nat.bits)).map Sum.inl := by
  induction ranks with
  | nil => rfl
  | cons rank rest ih =>
    change ((rank.bits.map (Sum.inr ∘ some)++[Sum.inr none])++encodeSteinerThinSeedRanks rest).map
      steinerThinSeedPacketWordSymbol =
      ((rank.bits.map (steinerGraphSeedWordSymbol ∘ some)++[steinerGraphSeedWordSymbol none])++
        encodeSteinerThinSeedArcPairWords (rest.map Nat.bits)).map Sum.inl
    simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,ih]
    rfl

private def thinSeedPacketThen {first middle last : ThinSeedPacketHost.Cfg} {x y : ℕ}
    (before : ThinSeedPacketRun first middle x) (after : ThinSeedPacketRun middle last y) : ThinSeedPacketRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinSeedPacketDecode (m width : ℕ) (bits : List Bool)
    (unread ranks : ThinSeedPacketSeedWord) (keys archive : ThinSeedPacketGraph) (clock : ℕ)
    (child : EvalsToInTime ThinSeedPacketRanks.step (steinerUnaryThinSeedRanksStart m bits [])
      (some (steinerUnaryThinSeedRanksHalted m width unread ranks)) clock) :
    ThinSeedPacketRun (steinerUnaryThinSeedPacketsStart m bits keys archive)
      (thinSeedPacketPhase (some .inspect) m width unread ranks keys archive) clock := by
  let first := steinerUnaryThinSeedRanksStart m bits []
  let last := steinerUnaryThinSeedRanksHalted m width unread ranks
  let extra := thinSeedPacketTapes (fun _ => []) keys archive
  have lift := StackIndexEmbedding.mountedReturn_run thinSeedPacketRankSlots thinSeedPacketRankTag .inspect extra
    (base := ThinSeedPacketRanks.m) (host := thinSeedPacketProgram) (fun _ => rfl) child
  change ThinSeedPacketRun
    ⟨some ThinSeedPacketHost.main,thinSeedPacketInitial,StackIndexEmbedding.tapesAt thinSeedPacketRankSlots
      (fun i => (first.stk i).map steinerThinSeedPacketWordSymbol) extra⟩
    ⟨some .inspect,thinSeedPacketInitial,StackIndexEmbedding.tapesAt thinSeedPacketRankSlots
      (fun i => (last.stk i).map steinerThinSeedPacketWordSymbol) extra⟩ clock at lift
  simp only [extra,thinSeedPacketRankTapes] at lift
  exact lift

private def thinSeedPacketInspect (m width : ℕ) (head : SteinerSeedWordsSymbol) (tail ranks : ThinSeedPacketSeedWord)
    (keys archive : ThinSeedPacketGraph) :
    ThinSeedPacketRun (thinSeedPacketPhase (some .inspect) m width (head::tail) ranks keys archive)
      (thinSeedPacketPhase (some thinSeedPacketPairEntry) m width (head::tail) ranks keys archive) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def thinSeedPacketPair (m width : ℕ) (unread ranks : ThinSeedPacketSeedWord)
    (keys stored old new : ThinSeedPacketGraph) (clock : ℕ)
    (rankEncoding : ranks.map steinerThinSeedPacketWordSymbol = stored.map Sum.inl)
    (child : EvalsToInTime ThinSeedPacketPairs.step (steinerUnaryThinSeedArcPairsStart keys stored old)
      (some (steinerUnaryThinSeedArcPairsHalted new)) clock) :
    ThinSeedPacketRun (thinSeedPacketPhase (some thinSeedPacketPairEntry) m width unread ranks keys old)
      (steinerUnaryThinSeedPacketsHalted m width unread [] new) (clock+1) := by
  let extra := thinSeedPacketTapes (steinerUnaryThinSeedRanksHalted m width unread []).stk [] []
  have lift := StackIndexEmbedding.mountedReturn_run thinSeedPacketPairSlots thinSeedPacketPairTag .finish extra
    (base := ThinSeedPacketPairs.m) (host := thinSeedPacketProgram) (fun _ => rfl) child
  change ThinSeedPacketRun
    ⟨some thinSeedPacketPairEntry,thinSeedPacketInitial,StackIndexEmbedding.tapesAt thinSeedPacketPairSlots
      (fun i => ((steinerUnaryThinSeedArcPairsStart keys stored old).stk i).map Sum.inl) extra⟩
    ⟨some .finish,thinSeedPacketInitial,StackIndexEmbedding.tapesAt thinSeedPacketPairSlots
      (fun i => ((steinerUnaryThinSeedArcPairsHalted new).stk i).map Sum.inl) extra⟩ clock at lift
  simp only [thinSeedPacketPairStart_tapes,thinSeedPacketPairHalted_tapes] at lift
  rw [show StackIndexEmbedding.tapesAt thinSeedPacketPairSlots
      (fun i => ((![keys,stored,[],old] : Fin 4 → ThinSeedPacketGraph) i).map Sum.inl) extra = _
      from thinSeedPacketSlotsChart m width unread ranks keys stored old rankEncoding,
    show StackIndexEmbedding.tapesAt thinSeedPacketPairSlots
      (fun i => ((![[],[],[],new] : Fin 4 → ThinSeedPacketGraph) i).map Sum.inl) extra = _
      from thinSeedPacketSlotsChart m width unread [] [] [] new rfl] at lift
  have finish : ThinSeedPacketRun (thinSeedPacketPhase (some .finish) m width unread [] [] new)
      (steinerUnaryThinSeedPacketsHalted m width unread [] new) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinSeedPacketThen lift finish

/-- Build each typed sample row from that arc's own block in the supplied order. -/
def steinerThinSeedPacketRows {n : ℕ} (m : ℕ)
    (input : List ((Fin n × Fin n) × (Fin (thinModuloWidth m) → Bool))) : List (BinaryThinThresholdRow n) :=
  input.map fun (arc,bits) =>
    ⟨arc,(arc.1.val.bits,arc.2.val.bits),((uniformBitsEquiv (thinModuloWidth m) bits).val%m).bits⟩

/-- A complete fair seed and a list of arcs in the same order produce the exact rounding rows. -/
noncomputable def steinerUnaryThinSeedPacketsMachine_rows {n : ℕ} (m : ℕ)
    (input : List ((Fin n × Fin n) × (Fin (thinModuloWidth m) → Bool)))
    (tail : List Bool) (archive : ThinSeedPacketGraph) (count : input.length=m) :
    let arcs := input.map Prod.fst
    let words := input.map Prod.snd
    let samples := steinerThinSeedPacketRows m input
    ThinSeedPacketRun (steinerUnaryThinSeedPacketsStart m (words.flatMap List.ofFn++tail)
      (encodeSteinerUnaryCutRowStream arcs) archive)
      (steinerUnaryThinSeedPacketsHalted m (thinModuloWidth m) (Sum.inl false::tail.map (Sum.inr ∘ some)) []
        ((encodeSteinerUnaryThinRoundingSampleStream samples).reverse++archive))
      (84*m^3+41*m^2+2*n*m+74*m+31) := by
  intro arcs words samples
  let ranks := words.map (fun bits => (uniformBitsEquiv (thinModuloWidth m) bits).val%m)
  let raw := words.flatMap List.ofFn++tail
  let queue := Sum.inl false::tail.map (Sum.inr ∘ some)
  let width := thinModuloWidth m
  let keys := encodeSteinerUnaryCutRowStream arcs
  let oldRanks := (encodeSteinerThinSeedRanks ranks).reverse
  let packedRanks := (encodeSteinerThinSeedArcPairWords (ranks.map Nat.bits)).reverse
  let result := (encodeSteinerUnaryThinRoundingSampleStream samples).reverse++archive
  have rankChild := steinerUnaryThinSeedRanksMachine_rows m words tail [] (by simpa only [words,List.length_map] using count)
  dsimp only at rankChild
  rw [List.append_nil] at rankChild
  have first := thinSeedPacketDecode m width raw queue oldRanks keys archive _ rankChild
  have inspected := thinSeedPacketInspect m width (Sum.inl false) (tail.map (Sum.inr ∘ some)) oldRanks keys archive
  have bitsBound (row : BinaryThinThresholdRow n) (present : row ∈ samples) : row.sample.length≤m := by
    obtain ⟨⟨arc,bits⟩,member,rfl⟩ := List.mem_map.mp present
    have positive : 0<m := by rw [← count]; exact List.length_pos_of_mem member
    let rank := (uniformBitsEquiv (thinModuloWidth m) bits).val%m
    change rank.bits.length≤m
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.mod_lt _ positive).le
  have arcOrder : samples.map BinaryThinThresholdRow.arc=arcs := by
    simp only [samples,arcs,steinerThinSeedPacketRows,List.map_map]
    rfl
  have rankOrder : samples.map BinaryThinThresholdRow.sample=ranks.map Nat.bits := by
    simp only [samples,ranks,words,steinerThinSeedPacketRows,List.map_map]
    rfl
  have pairChild := steinerUnaryThinSeedArcPairsMachine_bounded samples m bitsBound archive
  dsimp only at pairChild
  rw [arcOrder,rankOrder,show samples.length=m by simpa only [samples,steinerThinSeedPacketRows,List.length_map] using count]
    at pairChild
  have encoded : oldRanks.map steinerThinSeedPacketWordSymbol=packedRanks.map Sum.inl := by
    simp only [oldRanks,packedRanks,List.map_reverse,thinSeedPacketRankWords]
  have last := thinSeedPacketPair m width queue oldRanks keys packedRanks archive result _ encoded pairChild
  have run := thinSeedPacketThen (thinSeedPacketThen first inspected) last
  rw [show (84*m^3+39*m^2+71*m+27)+1+(((2*n+2*m+3)*m+2)+1) =
    84*m^3+41*m^2+2*n*m+74*m+31 by ring] at run
  exact run

/-- A short seed leaves the entire arc queue and the prior service archive intact. -/
noncomputable def steinerUnaryThinSeedPacketsMachine_short (m : ℕ) (bits : List Bool)
    (keys archive : ThinSeedPacketGraph) (short : bits.length<m*thinModuloWidth m) :
    ThinSeedPacketRun (steinerUnaryThinSeedPacketsStart m bits keys archive)
      (steinerUnaryThinSeedPacketsHalted m (thinModuloWidth m) [] keys archive) (6*m^2+29*m+28) := by
  have first := thinSeedPacketDecode m (thinModuloWidth m) bits [] [] keys archive _
    (steinerUnaryThinSeedRanksMachine_short m bits [] short)
  have stop : ThinSeedPacketRun (thinSeedPacketPhase (some .inspect) m (thinModuloWidth m) [] [] keys archive)
      (steinerUnaryThinSeedPacketsHalted m (thinModuloWidth m) [] keys archive) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinSeedPacketThen first stop
  rw [show (6*m^2+29*m+27)+1=6*m^2+29*m+28 by omega] at run
  exact run

end OnlineReachabilityPreservers
