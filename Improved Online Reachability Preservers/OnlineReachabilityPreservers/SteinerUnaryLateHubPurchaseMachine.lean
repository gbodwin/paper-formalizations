import OnlineReachabilityPreservers.SteinerUnarySccSourceMachine
import OnlineReachabilityPreservers.SteinerUnaryLateHubLegsMachine

/-! Combine the two original-graph preservers for the ordered late hub legs. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubPurchaseArc (n : ℕ) := Fin n × Fin n
private abbrev HubPurchaseSymbol := SteinerGraphSeedStartSymbol
private abbrev HubPurchaseWord := List HubPurchaseSymbol
private abbrev HubPurchaseSink := steinerUnarySccPreserverMachine
private abbrev HubPurchaseSource := steinerUnarySccSourceMachine
private abbrev HubPurchasePorts := Fin (173+(178+2))
private def hubPurchaseDivider : HubPurchaseSymbol := steinerGraphSeedEarlyDivider

/-- The two ordered hub-leg streams feed the corresponding restricted preservers. -/
noncomputable def steinerUnaryLateHubPurchaseRows {n : ℕ} (graph incoming outgoing : List (HubPurchaseArc n)) :
    List (HubPurchaseArc n) :=
  steinerUnarySccPreserverRows false graph incoming++steinerUnarySccSourceRows graph outgoing

/-- The union obtained from the actual ordered hit requests is exactly the Section 5 hub preserver. -/
theorem steinerUnaryLateHubPurchaseRows_hit {n : ℕ} (graph demands : List (HubPurchaseArc n)) (hubs : Finset (Fin n)) :
    let legs := hitRequests graph.toFinset hubs demands
    (steinerUnaryLateHubPurchaseRows graph (legs.map Prod.fst) (legs.map Prod.snd)).toFinset =
      hubPreserver graph.toFinset hubs demands := by
  intro legs
  rw [steinerUnaryLateHubPurchaseRows,List.toFinset_append,steinerUnarySccPreserverRows_toFinset,steinerUnarySccSourceRows_toFinset]
  rfl

/-- The joined answer uses at most two complete original-graph preserver words. -/
theorem steinerUnaryLateHubPurchaseRows_encoded_length_le {n : ℕ} (graph incoming outgoing : List (HubPurchaseArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnaryLateHubPurchaseRows graph incoming outgoing)).length≤4*n*(2*n+n^2) := by
  have concat : encodeSteinerUnaryCutRowStream (steinerUnaryLateHubPurchaseRows graph incoming outgoing)=
      encodeSteinerUnaryCutRowStream (steinerUnarySccPreserverRows false graph incoming)++
        encodeSteinerUnaryCutRowStream (steinerUnarySccSourceRows graph outgoing) := by
    simp only [steinerUnaryLateHubPurchaseRows,encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]
  rw [concat,List.length_append,steinerUnarySccSourceRows,steinerUnaryCutRowStream_swap_length]
  have left := steinerUnarySccPreserverRows_encoded_length_le false graph incoming
  have right := steinerUnarySccPreserverRows_encoded_length_le false (graph.map Prod.swap) (outgoing.map Prod.swap)
  calc
    _ ≤ 2*n*(2*n+n^2)+2*n*(2*n+n^2) := Nat.add_le_add left right
    _ = _ := by ring

private instance : DecidableEq HubPurchaseSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype HubPurchaseSymbol := HubPurchaseSink.Γk₀Fin
private instance : Fintype HubPurchaseSink.Λ := HubPurchaseSink.ΛFin
private instance : Fintype HubPurchaseSink.σ := HubPurchaseSink.σFin
private instance : Fintype HubPurchaseSource.Λ := HubPurchaseSource.ΛFin
private instance : Fintype HubPurchaseSource.σ := HubPurchaseSource.σFin

private inductive HubPurchaseLabel where
  | copy (result : Bool) | restore (result : Bool)
  | mark | transfer (result : Bool)
  | sink (state : HubPurchaseSink.Λ) | source (state : HubPurchaseSource.Λ)
  | finish
  deriving Fintype

private abbrev HubPurchaseRegister := Option HubPurchaseSymbol × HubPurchaseSink.σ × HubPurchaseSource.σ
private abbrev HubPurchaseCode := StackMachineTag.Program HubPurchasePorts HubPurchaseSymbol HubPurchaseLabel HubPurchaseRegister
private def hubPurchaseInitial : HubPurchaseRegister := (none,HubPurchaseSink.initialState,HubPurchaseSource.initialState)
private def hubPurchaseRecord (seen : Option HubPurchaseSymbol) : HubPurchaseRegister := (seen,hubPurchaseInitial.2)
private def hubPurchaseSinkEntry : HubPurchaseSink.Λ := (steinerUnarySccPreserverStart false [] []).l.getD HubPurchaseSink.main

private def hubPurchaseLeft : Fin 173 ↪ HubPurchasePorts := Fin.castAddEmb (178+2)
private def hubPurchaseRight : Fin 178 ↪ HubPurchasePorts := (Fin.castAddEmb 2).trans (Fin.natAddEmb 173)
private def hubPurchaseScratch : Fin 2 ↪ HubPurchasePorts := (Fin.natAddEmb 178).trans (Fin.natAddEmb 173)

private def hubPurchaseSinkTag : StackMachineTag HubPurchaseSymbol HubPurchaseSymbol
    HubPurchaseSink.Λ HubPurchaseLabel HubPurchaseSink.σ HubPurchaseRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state,HubPurchaseSource.initialState)
  readRegister := fun state => state.2.1
  writeLabel := .sink
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubPurchaseSourceTag : StackMachineTag HubPurchaseSymbol HubPurchaseSymbol
    HubPurchaseSource.Λ HubPurchaseLabel HubPurchaseSource.σ HubPurchaseRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,HubPurchaseSink.initialState,state)
  readRegister := fun state => state.2.2
  writeLabel := .source
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubPurchaseCopy (result : Bool) : StackWordCopy HubPurchasePorts HubPurchaseSymbol HubPurchaseLabel HubPurchaseRegister where
  source := if result then hubPurchaseLeft 70 else hubPurchaseRight 173
  scratch := hubPurchaseScratch 0
  destination := hubPurchaseScratch 1
  source_scratch := by cases result <;> decide
  source_destination := by cases result <;> decide
  scratch_destination := by decide
  scan := .copy result
  restore := .restore result
  after := some (if result then .transfer true else .mark)
  initial := hubPurchaseInitial
  record := hubPurchaseRecord
  read := Prod.fst
  read_record _ := rfl

private def hubPurchaseTransfer (result : Bool) : StackPrefixMove HubPurchasePorts HubPurchaseSymbol HubPurchaseLabel HubPurchaseRegister where
  source := hubPurchaseScratch 1
  destination := if result then hubPurchaseRight 70 else hubPurchaseLeft 52
  apart := by cases result <;> decide
  delimiter := none
  insert := []
  again := .transfer result
  after := some (if result then .finish else .sink hubPurchaseSinkEntry)
  initial := hubPurchaseInitial
  record := hubPurchaseRecord
  read := Prod.fst
  read_record _ := rfl

private def hubPurchaseProgram : HubPurchaseLabel → HubPurchaseCode
  | .copy result => (hubPurchaseCopy result).scanCode
  | .restore result => (hubPurchaseCopy result).restorePart.code
  | .mark => push (hubPurchaseLeft 52) (fun _ => hubPurchaseDivider) (goto fun _ => .transfer false)
  | .transfer result => (hubPurchaseTransfer result).code
  | .sink state => StackIndexEmbedding.statement hubPurchaseLeft <|
      hubPurchaseSinkTag.returningStatement (.source HubPurchaseSource.main) (HubPurchaseSink.m state)
  | .source state => StackIndexEmbedding.statement hubPurchaseRight <|
      hubPurchaseSourceTag.returningStatement (.copy true) (HubPurchaseSource.m state)
  | .finish => halt

/-- Execute both restricted directions and join their original purchased edge lists. -/
abbrev steinerUnaryLateHubPurchaseMachine : FinTM2 where
  K := HubPurchasePorts
  k₀ := hubPurchaseRight 173
  k₁ := hubPurchaseRight 70
  Γ _ := HubPurchaseSymbol
  Λ := HubPurchaseLabel
  σ := HubPurchaseRegister
  main := .copy false
  initialState := hubPurchaseInitial
  m := hubPurchaseProgram

private abbrev HubPurchaseHost := steinerUnaryLateHubPurchaseMachine
private abbrev HubPurchaseLeftTapes := Fin 173 → HubPurchaseWord
private abbrev HubPurchaseRightTapes := Fin 178 → HubPurchaseWord
private abbrev HubPurchaseTapes := HubPurchasePorts → HubPurchaseWord
private def hubPurchaseTapes (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (reverse : HubPurchaseWord) : HubPurchaseTapes :=
  Fin.addCases left (Fin.addCases right ![[],reverse])
private def hubPurchaseCfg (label : Option HubPurchaseLabel) (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes)
    (reverse : HubPurchaseWord := []) : HubPurchaseHost.Cfg := ⟨label,hubPurchaseInitial,hubPurchaseTapes left right reverse⟩
private abbrev HubPurchaseRun (first last : HubPurchaseHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime HubPurchaseHost.step first (some last) ticks

private def hubPurchaseLeftInput (queue suffix : HubPurchaseWord) : HubPurchaseLeftTapes := fun i =>
  if i=52 then suffix else if i=63 then queue else []

/-- Supply one full graph, two ordered bare demand lists, and any following data. -/
def steinerUnaryLateHubPurchaseStart (graph incoming outgoing suffix : HubPurchaseWord) : HubPurchaseHost.Cfg :=
  hubPurchaseCfg (some (.copy false)) (hubPurchaseLeftInput incoming suffix)
    (steinerUnarySccSourceStart graph outgoing []).stk

/-- The joined original arcs follow the left and right workers' preserved execution archives. -/
def steinerUnaryLateHubPurchaseHalted (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes)
    (result : HubPurchaseWord) : HubPurchaseHost.Cfg := hubPurchaseCfg none left (Function.update right 70 result)

private def hubPurchaseOne {first last : HubPurchaseHost.Cfg} (step : HubPurchaseHost.step first=some last) :
    HubPurchaseRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def hubPurchaseThen {first middle last : HubPurchaseHost.Cfg} {x y : ℕ}
    (before : HubPurchaseRun first middle x) (after : HubPurchaseRun middle last y) :
    HubPurchaseRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubPurchaseAtLeft (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (reverse : HubPurchaseWord) (i : Fin 173) :
    hubPurchaseTapes left right reverse (hubPurchaseLeft i)=left i := by
  change Fin.addCases (motive := fun _ => HubPurchaseWord) left
    (Fin.addCases (motive := fun _ => HubPurchaseWord) right ![[],reverse]) (Fin.castAdd _ i)=_
  rw [Fin.addCases_left]

private theorem hubPurchaseAtRight (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (reverse : HubPurchaseWord) (i : Fin 178) :
    hubPurchaseTapes left right reverse (hubPurchaseRight i)=right i := by
  change Fin.addCases (motive := fun _ => HubPurchaseWord) left
    (Fin.addCases (motive := fun _ => HubPurchaseWord) right ![[],reverse]) (Fin.natAdd 173 (Fin.castAdd 2 i))=_
  rw [Fin.addCases_right,Fin.addCases_left]

private theorem hubPurchaseAtScratch (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (reverse : HubPurchaseWord) (i : Fin 2) :
    hubPurchaseTapes left right reverse (hubPurchaseScratch i)=(![[],reverse] : Fin 2 → HubPurchaseWord) i := by
  change Fin.addCases (motive := fun _ => HubPurchaseWord) left
    (Fin.addCases (motive := fun _ => HubPurchaseWord) right ![[],reverse]) (Fin.natAdd 173 (Fin.natAdd 178 i))=_
  rw [Fin.addCases_right,Fin.addCases_right]

private theorem hubPurchaseTapesExt (a b : HubPurchaseTapes)
    (left : ∀ i, a (hubPurchaseLeft i)=b (hubPurchaseLeft i)) (right : ∀ i, a (hubPurchaseRight i)=b (hubPurchaseRight i))
    (scratch : ∀ i, a (hubPurchaseScratch i)=b (hubPurchaseScratch i)) : a=b := by
  funext p
  exact Fin.addCases (motive := fun p => a p=b p) left
    (fun i => Fin.addCases (motive := fun q => a (Fin.natAdd 173 q)=b (Fin.natAdd 173 q)) right scratch i) p

private theorem hubPurchaseLeftRight (i : Fin 173) (j : Fin 178) : hubPurchaseLeft i≠hubPurchaseRight j := by
  intro same
  have width := i.isLt
  have values : i.val=173+j.val := congrArg Fin.val same
  omega
private theorem hubPurchaseLeftScratch (i : Fin 173) (j : Fin 2) : hubPurchaseLeft i≠hubPurchaseScratch j := by
  intro same
  have width := i.isLt
  have values : i.val=173+(178+j.val) := congrArg Fin.val same
  omega
private theorem hubPurchaseRightScratch (i : Fin 178) (j : Fin 2) : hubPurchaseRight i≠hubPurchaseScratch j := by
  intro same
  have width := i.isLt
  have values : 173+i.val=173+(178+j.val) := congrArg Fin.val same
  omega

private theorem hubPurchaseSourceInput (graph outgoing : HubPurchaseWord) (i : Fin 178) :
    (steinerUnarySccSourceStart graph outgoing []).stk i=
      if i=63 then outgoing else if i=173 then graph else [] := by
  change (if i=173 then graph else if i=174 then [] else if low : i.val<173 then
    (if (⟨i.val,low⟩ : Fin 173)=52 then [] else if (⟨i.val,low⟩ : Fin 173)=63 then outgoing else [])
    else [])=_
  by_cases atDemand : i=63
  · subst i
    rfl
  by_cases atGraph : i=173
  · subst i
    rfl
  by_cases scratch : i=174
  · subst i
    rfl
  by_cases low : i.val<173
  · have other : (⟨i.val,low⟩ : Fin 173)≠63 := by
      intro same
      exact atDemand (Fin.ext (congrArg (Fin.val : Fin 173 → ℕ) same))
    simp [atDemand,atGraph,scratch,low,other]
  · simp [atDemand,atGraph,scratch,low]

/-- The two chronological histories and the original graph can be supplied directly, with the graph tail on its own tape. -/
theorem steinerUnaryLateHubPurchaseStart_stk (graph incoming outgoing suffix : HubPurchaseWord) :
    (steinerUnaryLateHubPurchaseStart graph incoming outgoing suffix).stk=fun p =>
      if p=52 then suffix else if p=63 then incoming else if p=236 then outgoing else if p=346 then graph else [] := by
  change hubPurchaseTapes (hubPurchaseLeftInput incoming suffix) (steinerUnarySccSourceStart graph outgoing []).stk []=_
  apply hubPurchaseTapesExt
  · intro i
    have atSuffix : hubPurchaseLeft i=52 ↔ i=52 := by
      change hubPurchaseLeft i=hubPurchaseLeft 52 ↔ i=52
      exact hubPurchaseLeft.injective.eq_iff
    have atIncoming : hubPurchaseLeft i=63 ↔ i=63 := by
      change hubPurchaseLeft i=hubPurchaseLeft 63 ↔ i=63
      exact hubPurchaseLeft.injective.eq_iff
    have awayOutgoing : hubPurchaseLeft i≠236 := hubPurchaseLeftRight i 63
    have awayGraph : hubPurchaseLeft i≠346 := hubPurchaseLeftRight i 173
    simp only [hubPurchaseAtLeft,hubPurchaseLeftInput,atSuffix,atIncoming,awayOutgoing,awayGraph,ite_false]
  · intro i
    have awaySuffix : hubPurchaseRight i≠52 := (hubPurchaseLeftRight 52 i).symm
    have awayIncoming : hubPurchaseRight i≠63 := (hubPurchaseLeftRight 63 i).symm
    have atOutgoing : hubPurchaseRight i=236 ↔ i=63 := by
      change hubPurchaseRight i=hubPurchaseRight 63 ↔ i=63
      exact hubPurchaseRight.injective.eq_iff
    have atGraph : hubPurchaseRight i=346 ↔ i=173 := by
      change hubPurchaseRight i=hubPurchaseRight 173 ↔ i=173
      exact hubPurchaseRight.injective.eq_iff
    simp only [hubPurchaseAtRight,hubPurchaseSourceInput,awaySuffix,awayIncoming,atOutgoing,atGraph,ite_false]
  · intro i
    have awaySuffix : hubPurchaseScratch i≠52 := (hubPurchaseLeftScratch 52 i).symm
    have awayIncoming : hubPurchaseScratch i≠63 := (hubPurchaseLeftScratch 63 i).symm
    have awayOutgoing : hubPurchaseScratch i≠236 := (hubPurchaseRightScratch 63 i).symm
    have awayGraph : hubPurchaseScratch i≠346 := (hubPurchaseRightScratch 173 i).symm
    simp only [hubPurchaseAtScratch,awaySuffix,awayIncoming,awayOutgoing,awayGraph,ite_false]
    fin_cases i <;> rfl

private theorem hubPurchaseSetLeft (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (reverse word : HubPurchaseWord)
    (port : Fin 173) : Function.update (hubPurchaseTapes left right reverse) (hubPurchaseLeft port) word=
      hubPurchaseTapes (Function.update left port word) right reverse := by
  apply hubPurchaseTapesExt
  · intro i
    by_cases same : i=port
    · subst i
      simp only [Function.update_self,hubPurchaseAtLeft]
    · have outside : hubPurchaseLeft i≠hubPurchaseLeft port := fun h => same (hubPurchaseLeft.injective h)
      simp only [Function.update_of_ne outside,hubPurchaseAtLeft,Function.update_of_ne same]
  · intro i
    simp only [Function.update_of_ne (hubPurchaseLeftRight port i).symm,hubPurchaseAtRight]
  · intro i
    simp only [Function.update_of_ne (hubPurchaseLeftScratch port i).symm,hubPurchaseAtScratch]

private theorem hubPurchaseSetRight (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (reverse word : HubPurchaseWord)
    (port : Fin 178) : Function.update (hubPurchaseTapes left right reverse) (hubPurchaseRight port) word=
      hubPurchaseTapes left (Function.update right port word) reverse := by
  apply hubPurchaseTapesExt
  · intro i
    simp only [Function.update_of_ne (hubPurchaseLeftRight i port),hubPurchaseAtLeft]
  · intro i
    by_cases same : i=port
    · subst i
      simp only [Function.update_self,hubPurchaseAtRight]
    · have outside : hubPurchaseRight i≠hubPurchaseRight port := fun h => same (hubPurchaseRight.injective h)
      simp only [Function.update_of_ne outside,hubPurchaseAtRight,Function.update_of_ne same]
  · intro i
    simp only [Function.update_of_ne (hubPurchaseRightScratch port i).symm,hubPurchaseAtScratch]

/-- Install the copied original graph directly on the right worker's input tape. -/
theorem steinerUnaryLateHubPurchaseStart_set_raw (graph incoming outgoing suffix word : HubPurchaseWord) :
    Function.update (steinerUnaryLateHubPurchaseStart graph incoming outgoing suffix).stk 346 word=
      (steinerUnaryLateHubPurchaseStart word incoming outgoing suffix).stk := by
  change Function.update (hubPurchaseTapes (hubPurchaseLeftInput incoming suffix)
      (steinerUnarySccSourceStart graph outgoing []).stk []) (hubPurchaseRight 173) word=_
  rw [hubPurchaseSetRight,steinerUnarySccSourceStart_set_raw]
  rfl

private theorem hubPurchaseSetReversed (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (reverse word : HubPurchaseWord) :
    Function.update (hubPurchaseTapes left right reverse) (hubPurchaseScratch 1) word=hubPurchaseTapes left right word := by
  apply hubPurchaseTapesExt
  · intro i
    simp only [Function.update_of_ne (hubPurchaseLeftScratch i 1),hubPurchaseAtLeft]
  · intro i
    simp only [Function.update_of_ne (hubPurchaseRightScratch i 1),hubPurchaseAtRight]
  · intro i
    fin_cases i <;> rfl

private def hubPurchaseCopyRun (result : Bool) (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) :
    let word := if result then left 70 else right 173
    HubPurchaseRun (hubPurchaseCfg (some (.copy result)) left right)
      (hubPurchaseCfg (hubPurchaseCopy result).after left right word.reverse) (2*word.length+2) := by
  intro word
  let tapes := hubPurchaseTapes left right []
  let part := hubPurchaseCopy result
  have owns : tapes part.source=word := by
    cases result
    · exact hubPurchaseAtRight _ _ _ _
    · exact hubPurchaseAtLeft _ _ _ _
  have scratch : tapes part.scratch=[] := hubPurchaseAtScratch _ _ _ 0
  have copy := part.run (host := hubPurchaseProgram) rfl rfl word tapes owns scratch
  change HubPurchaseRun (hubPurchaseCfg (some (.copy result)) left right)
    ⟨part.after,hubPurchaseInitial,Function.update tapes (hubPurchaseScratch 1)
      (word.reverse++hubPurchaseTapes left right [] (hubPurchaseScratch 1))⟩ (2*word.length+2) at copy
  have clear : hubPurchaseTapes left right [] (hubPurchaseScratch 1)=[] := hubPurchaseAtScratch _ _ _ 1
  simp only [tapes,clear,List.append_nil,hubPurchaseSetReversed] at copy
  exact copy

private def hubPurchaseTransferRun (result : Bool) (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) (word : HubPurchaseWord) :
    let newLeft := if result then left else Function.update left 52 (word++left 52)
    let newRight := if result then Function.update right 70 (word++right 70) else right
    HubPurchaseRun (hubPurchaseCfg (some (.transfer result)) left right word.reverse)
      (hubPurchaseCfg (hubPurchaseTransfer result).after newLeft newRight) (word.length+1) := by
  intro newLeft newRight
  let part := hubPurchaseTransfer result
  let tapes := hubPurchaseTapes left right word.reverse
  have read : tapes part.source=word.reverse := hubPurchaseAtScratch _ _ _ 1
  have put := part.runAll (host := hubPurchaseProgram) rfl word.reverse tapes read rfl
  change HubPurchaseRun (hubPurchaseCfg (some (.transfer result)) left right word.reverse)
    ⟨part.after,hubPurchaseInitial,Function.update
      (Function.update tapes part.destination ([]++word.reverse.reverse++tapes part.destination)) (hubPurchaseScratch 1) []⟩
    (word.reverse.length+1) at put
  cases result
  · simp only [show part.destination=hubPurchaseLeft 52 from rfl,tapes,List.nil_append,List.reverse_reverse,List.length_reverse,
      hubPurchaseAtLeft,hubPurchaseSetLeft,hubPurchaseSetReversed] at put
    exact put
  · simp only [show part.destination=hubPurchaseRight 70 from rfl,tapes,List.nil_append,List.reverse_reverse,List.length_reverse,
      hubPurchaseAtRight,hubPurchaseSetRight,hubPurchaseSetReversed] at put
    exact put

private theorem hubPurchaseMountLeft (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) :
    StackIndexEmbedding.tapesAt hubPurchaseLeft (fun i => (left i).map id) (hubPurchaseTapes (fun _ => []) right [])=
      hubPurchaseTapes left right [] := by
  apply hubPurchaseTapesExt
  · intro i
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,hubPurchaseAtLeft]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => hubPurchaseLeftRight j i),hubPurchaseAtRight,hubPurchaseAtRight]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => hubPurchaseLeftScratch j i),hubPurchaseAtScratch,hubPurchaseAtScratch]

private theorem hubPurchaseMountRight (left : HubPurchaseLeftTapes) (right : HubPurchaseRightTapes) :
    StackIndexEmbedding.tapesAt hubPurchaseRight (fun i => (right i).map id) (hubPurchaseTapes left (fun _ => []) [])=
      hubPurchaseTapes left right [] := by
  apply hubPurchaseTapesExt
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => (hubPurchaseLeftRight i j).symm),hubPurchaseAtLeft,hubPurchaseAtLeft]
  · intro i
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,hubPurchaseAtRight]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => hubPurchaseRightScratch j i),hubPurchaseAtScratch,hubPurchaseAtScratch]

private noncomputable def hubPurchaseSinkRun {n : ℕ} (graph incoming : List (HubPurchaseArc n))
    (right : HubPurchaseRightTapes) (suffix : HubPurchaseWord) :
    let first := steinerUnarySccPreserverStart false (encodeSteinerUnarySccCondensation graph suffix) (encodeSteinerUnaryCutRowStream incoming)
    let last := steinerUnarySccPreserverFinal false graph incoming suffix
    HubPurchaseRun (hubPurchaseCfg (some (.sink hubPurchaseSinkEntry)) first.stk right)
      (hubPurchaseCfg (some (.source HubPurchaseSource.main)) last.stk right)
      (steinerUnarySccPreserverClock.eval ((encodeSteinerUnarySccCondensation graph []).length+(encodeSteinerUnaryCutRowStream incoming).length)) := by
  intro first last
  let resume := HubPurchaseLabel.source HubPurchaseSource.main
  let extra := hubPurchaseTapes (fun _ => []) right []
  let mount := StackIndexEmbedding.mountedReturn hubPurchaseLeft hubPurchaseSinkTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run hubPurchaseLeft hubPurchaseSinkTag resume extra
    (base := HubPurchaseSink.m) (host := hubPurchaseProgram) (fun _ => rfl) (steinerUnarySccPreserverMachine_run false graph incoming suffix)
  have entered : mount first=hubPurchaseCfg (some (.sink hubPurchaseSinkEntry)) first.stk right := by
    apply congrArg (fun t : HubPurchaseTapes => (⟨some (.sink hubPurchaseSinkEntry),hubPurchaseInitial,t⟩ : HubPurchaseHost.Cfg))
    exact hubPurchaseMountLeft first.stk right
  have returned : mount last=hubPurchaseCfg (some resume) last.stk right := by
    apply congrArg (fun t : HubPurchaseTapes => (⟨some resume,hubPurchaseInitial,t⟩ : HubPurchaseHost.Cfg))
    exact hubPurchaseMountLeft last.stk right
  change HubPurchaseRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private noncomputable def hubPurchaseSourceFinal {n : ℕ} (graph outgoing : List (HubPurchaseArc n)) : HubPurchaseSource.Cfg :=
  let raw := steinerUnarySccConnectorGraphWord graph
  let result := steinerUnarySccPreserverFinal false (graph.map Prod.swap) (outgoing.map Prod.swap) []
  let rows := encodeSteinerUnaryCutRowStream (steinerUnarySccSourceRows graph outgoing)
  steinerUnarySccSourceHalted raw result.stk rows

/-- The exact final tape layout for the two typed request streams. -/
noncomputable def steinerUnaryLateHubPurchaseFinal {n : ℕ} (graph incoming outgoing : List (HubPurchaseArc n))
    (suffix : HubPurchaseWord) : HubPurchaseHost.Cfg :=
  let left := (steinerUnarySccPreserverFinal false graph incoming suffix).stk
  let right := (hubPurchaseSourceFinal graph outgoing).stk
  steinerUnaryLateHubPurchaseHalted left right (encodeSteinerUnaryCutRowStream (steinerUnaryLateHubPurchaseRows graph incoming outgoing))

/-- The saved original archive and purchased rows can be used directly by the coverage query. -/
theorem steinerUnaryLateHubPurchaseFinal_archive {n : ℕ} (graph incoming outgoing : List (HubPurchaseArc n))
    (suffix : HubPurchaseWord) :
    let result := steinerUnaryLateHubPurchaseFinal graph incoming outgoing suffix
    result.stk 53=(steinerUnarySccConnectorGraphWord graph).reverse ∧
      result.stk HubPurchaseHost.k₁=encodeSteinerUnaryCutRowStream (steinerUnaryLateHubPurchaseRows graph incoming outgoing) := by
  intro result
  constructor
  · dsimp only [result,steinerUnaryLateHubPurchaseFinal,steinerUnaryLateHubPurchaseHalted,hubPurchaseCfg]
    rw [show (53 : HubPurchasePorts)=hubPurchaseLeft 53 from rfl,hubPurchaseAtLeft]
    rfl
  · dsimp only [result,steinerUnaryLateHubPurchaseFinal,steinerUnaryLateHubPurchaseHalted,hubPurchaseCfg]
    rw [hubPurchaseAtRight,Function.update_self]

private noncomputable def hubPurchaseSourceRun {n : ℕ} (graph outgoing : List (HubPurchaseArc n)) (left : HubPurchaseLeftTapes) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let pairs := encodeSteinerUnaryCutRowStream outgoing
    let first := steinerUnarySccSourceStart raw pairs []
    let last := hubPurchaseSourceFinal graph outgoing
    HubPurchaseRun (hubPurchaseCfg (some (.source HubPurchaseSource.main)) left first.stk)
      (hubPurchaseCfg (some (.copy true)) left last.stk) (steinerUnarySccSourceClock.eval (raw.length+pairs.length)) := by
  intro raw pairs first last
  let resume := HubPurchaseLabel.copy true
  let extra := hubPurchaseTapes left (fun _ => []) []
  let mount := StackIndexEmbedding.mountedReturn hubPurchaseRight hubPurchaseSourceTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run hubPurchaseRight hubPurchaseSourceTag resume extra
    (base := HubPurchaseSource.m) (host := hubPurchaseProgram) (fun _ => rfl) (steinerUnarySccSourceMachine_run graph outgoing [])
  have entered : mount first=hubPurchaseCfg (some (.source HubPurchaseSource.main)) left first.stk := by
    apply congrArg (fun t : HubPurchaseTapes => (⟨some (.source HubPurchaseSource.main),hubPurchaseInitial,t⟩ : HubPurchaseHost.Cfg))
    exact hubPurchaseMountRight left first.stk
  have returned : mount last=hubPurchaseCfg (some resume) left last.stk := by
    apply congrArg (fun t : HubPurchaseTapes => (⟨some resume,hubPurchaseInitial,t⟩ : HubPurchaseHost.Cfg))
    exact hubPurchaseMountRight left last.stk
  change HubPurchaseRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem hubPurchaseClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound both restricted runs and the two word transfers. -/
noncomputable def steinerUnaryLateHubPurchaseClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccPreserverClock.comp (X+Polynomial.C 1)+steinerUnarySccSourceClock+
    Polynomial.C 6*X^3+Polynomial.C 12*X^2+Polynomial.C 3*X+Polynomial.C 8

/-- Compute the exact union word for the incoming and outgoing hit streams. -/
noncomputable def steinerUnaryLateHubPurchaseMachine_run {n : ℕ} (graph incoming outgoing : List (HubPurchaseArc n))
    (suffix : HubPurchaseWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let left := encodeSteinerUnaryCutRowStream incoming
    let right := encodeSteinerUnaryCutRowStream outgoing
    let leftResult := steinerUnarySccPreserverFinal false graph incoming suffix
    let rightResult := hubPurchaseSourceFinal graph outgoing
    let paid := encodeSteinerUnaryCutRowStream (steinerUnaryLateHubPurchaseRows graph incoming outgoing)
    HubPurchaseRun (steinerUnaryLateHubPurchaseStart raw left right suffix)
      (steinerUnaryLateHubPurchaseHalted leftResult.stk rightResult.stk paid)
      (steinerUnaryLateHubPurchaseClock.eval (raw.length+left.length+right.length)) := by
  intro raw left right leftResult rightResult paid
  let L := hubPurchaseLeftInput left suffix
  let R := (steinerUnarySccSourceStart raw right []).stk
  let marked := Function.update L 52 (hubPurchaseDivider::suffix)
  let input := encodeSteinerUnarySccCondensation graph suffix
  let startSink := steinerUnarySccPreserverStart false input left
  have copy := hubPurchaseCopyRun false L R
  have mark : HubPurchaseRun (hubPurchaseCfg (some .mark) L R raw.reverse)
      (hubPurchaseCfg (some (.transfer false)) marked R raw.reverse) 1 := by
    apply hubPurchaseOne
    change some (⟨some (.transfer false),hubPurchaseInitial,Function.update (hubPurchaseTapes L R raw.reverse)
      (hubPurchaseLeft 52) (hubPurchaseDivider::hubPurchaseTapes L R raw.reverse (hubPurchaseLeft 52))⟩ : HubPurchaseHost.Cfg)=_
    rw [hubPurchaseAtLeft,hubPurchaseSetLeft]
    rfl
  have frame := hubPurchaseTransferRun false marked R raw
  have prepared : Function.update marked 52 (raw++marked 52)=startSink.stk := by
    change Function.update (Function.update L 52 (hubPurchaseDivider::suffix)) 52
      (raw++Function.update L 52 (hubPurchaseDivider::suffix) 52)=_
    rw [Function.update_self,Function.update_idem,show raw++hubPurchaseDivider::suffix=input from rfl]
    change Function.update L 52 input=(steinerUnarySccPreserverStart false input left).stk
    rw [steinerUnarySccPreserverStart_stk]
    funext i
    by_cases graphPort : i=52
    · subst i
      rfl
    · simp [L,hubPurchaseLeftInput,graphPort]
  change HubPurchaseRun (hubPurchaseCfg (some (.transfer false)) marked R raw.reverse)
    (hubPurchaseCfg (some (.sink hubPurchaseSinkEntry)) (Function.update marked 52 (raw++marked 52)) R) (raw.length+1) at frame
  rw [prepared] at frame
  have incomingRun := hubPurchaseSinkRun graph incoming R suffix
  have outgoingRun := hubPurchaseSourceRun graph outgoing leftResult.stk
  let leftPaid := encodeSteinerUnaryCutRowStream (steinerUnarySccPreserverRows false graph incoming)
  let rightPaid := encodeSteinerUnaryCutRowStream (steinerUnarySccSourceRows graph outgoing)
  have joined : leftPaid++rightPaid=paid := by
    simp only [leftPaid,rightPaid,paid,steinerUnaryLateHubPurchaseRows,encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]
  have copyResult := hubPurchaseCopyRun true leftResult.stk rightResult.stk
  have moveResult := hubPurchaseTransferRun true leftResult.stk rightResult.stk leftPaid
  change HubPurchaseRun (hubPurchaseCfg (some (.transfer true)) leftResult.stk rightResult.stk leftPaid.reverse)
    (hubPurchaseCfg (some .finish) leftResult.stk (Function.update rightResult.stk 70 (leftPaid++rightPaid))) _ at moveResult
  rw [joined] at moveResult
  have finish : HubPurchaseRun (hubPurchaseCfg (some .finish) leftResult.stk (Function.update rightResult.stk 70 paid))
    (steinerUnaryLateHubPurchaseHalted leftResult.stk rightResult.stk paid) 1 := hubPurchaseOne rfl
  have all := hubPurchaseThen (hubPurchaseThen (hubPurchaseThen (hubPurchaseThen (hubPurchaseThen (hubPurchaseThen
    (hubPurchaseThen copy mark) frame) incomingRun) outgoingRun) copyResult) moveResult) finish
  let size := raw.length+left.length+right.length
  have nFits : n≤size := by
    have width : raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length := steinerUnarySccConnectorGraphWord_length graph
    dsimp [size]
    omega
  have rawFits : raw.length≤size := by dsimp [size]; omega
  have sinkWidth : (encodeSteinerUnarySccCondensation graph []).length=raw.length+1 := by
    change (raw++[hubPurchaseDivider]).length=_
    simp
  have sinkTick : steinerUnarySccPreserverClock.eval ((encodeSteinerUnarySccCondensation graph []).length+left.length)≤
      steinerUnarySccPreserverClock.eval (size+1) := hubPurchaseClockMono _ (by rw [sinkWidth]; dsimp [size]; omega)
  have sourceTick : steinerUnarySccSourceClock.eval (raw.length+right.length)≤steinerUnarySccSourceClock.eval size :=
    hubPurchaseClockMono _ (by dsimp [size]; omega)
  have outputFits : leftPaid.length≤2*size^3+4*size^2 := by
    calc
      _ ≤ 2*n*(2*n+n^2) := steinerUnarySccPreserverRows_encoded_length_le false graph incoming
      _ = 2*n^3+4*n^2 := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left nFits 3))
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left nFits 2))
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change (2*raw.length+2)+1+(raw.length+1)+steinerUnarySccPreserverClock.eval ((encodeSteinerUnarySccCondensation graph []).length+left.length)+
    steinerUnarySccSourceClock.eval (raw.length+right.length)+(2*leftPaid.length+2)+(leftPaid.length+1)+1≤
      steinerUnaryLateHubPurchaseClock.eval size
  simp only [steinerUnaryLateHubPurchaseClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
