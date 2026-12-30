import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerSeedLowCellLookupMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedLowCellsMachine

/-! Read supplied seed positions directly from the original graph and supplied fair tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphLookupSymbol := SteinerSeedLowCellLookupSymbol
private abbrev GraphLookupStart (h : ℕ) := steinerUnaryGraphSeedLowCellsMachine h
private abbrev GraphLookupRead := steinerSeedLowCellLookupMachine
private abbrev GraphLookupStartLabel := (GraphLookupStart 0).Λ
private abbrev GraphLookupStartRegister := (GraphLookupStart 0).σ

private instance : Fintype GraphLookupStartLabel := (GraphLookupStart 0).ΛFin
private instance : Fintype GraphLookupStartRegister := (GraphLookupStart 0).σFin
private instance : Fintype GraphLookupRead.Λ := GraphLookupRead.ΛFin
private instance : Fintype GraphLookupRead.σ := GraphLookupRead.σFin

private inductive GraphLookupLabel where
  | save | sample (label : GraphLookupStartLabel) | inspect | restore | discard
  | lookup (label : GraphLookupRead.Λ) | finish
  deriving Fintype

private abbrev GraphLookupRegister := Option GraphLookupSymbol × GraphLookupStartRegister × GraphLookupRead.σ
private abbrev GraphLookupCode := StackMachineTag.Program (Fin 32) GraphLookupSymbol GraphLookupLabel GraphLookupRegister

private def graphLookupRegister (seen : Option GraphLookupSymbol) : GraphLookupRegister :=
  (seen,(GraphLookupStart 0).initialState,GraphLookupRead.initialState)
private def graphLookupInitial := graphLookupRegister none
private def graphLookupStartLabel : GraphLookupLabel := .sample (GraphLookupStart 0).main
private def graphLookupReadLabel : GraphLookupLabel := .lookup GraphLookupRead.main
private def graphLookupDivider := steinerSeedLowCellLookupQueryDivider

private def graphLookupStartSlots : Fin 31 ↪ Fin 32 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 32) 17).toEmbedding
private def graphLookupReadSlots : Fin 20 ↪ Fin 32 := Fin.castLEEmb (by decide)

private def graphLookupStartTag : StackMachineTag SteinerGraphSeedStartSymbol GraphLookupSymbol GraphLookupStartLabel
    GraphLookupLabel GraphLookupStartRegister GraphLookupRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (none,r,GraphLookupRead.initialState)
  readRegister r := r.2.1
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphLookupReadTag : StackMachineTag GraphLookupSymbol GraphLookupSymbol GraphLookupRead.Λ
    GraphLookupLabel GraphLookupRead.σ GraphLookupRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(GraphLookupStart 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .lookup
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphLookupTransfer (source destination : Fin 32) (apart : source ≠ destination)
    (delimiter : Option GraphLookupSymbol) (again after : GraphLookupLabel) :
    StackPrefixMove (Fin 32) GraphLookupSymbol GraphLookupLabel GraphLookupRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := some after
  initial := graphLookupInitial
  record := graphLookupRegister
  read := Prod.fst
  read_record _ := rfl

private def graphLookupSave := graphLookupTransfer 5 31 (by decide) (some graphLookupDivider) .save graphLookupStartLabel
private def graphLookupRestore := graphLookupTransfer 31 17 (by decide) none .restore graphLookupReadLabel

private def graphLookupNext (label : GraphLookupLabel) : GraphLookupCode :=
  load (fun _ => graphLookupInitial) (goto fun _ => label)

private def graphLookupProgram (h : ℕ) : GraphLookupLabel → GraphLookupCode
  | .save => graphLookupSave.code
  | .sample label => StackIndexEmbedding.statement graphLookupStartSlots
      (graphLookupStartTag.returningStatement .inspect ((GraphLookupStart h).m label))
  | .inspect => pop 17 (fun _ => graphLookupRegister) <|
      branch (fun r => r.1.isSome)
        (push 17 (fun r => r.1.getD graphLookupDivider) <|
          branch (fun r => decide (r.1 = some graphLookupDivider)) (graphLookupNext .discard)
            (push 17 (fun _ => graphLookupDivider) (graphLookupNext .restore)))
        (graphLookupNext .discard)
  | .restore => graphLookupRestore.code
  | .discard => pop 31 (fun _ => graphLookupRegister) <|
      branch (fun r => r.1.isSome) (graphLookupNext .discard) (load (fun _ => graphLookupInitial) halt)
  | .lookup label => StackIndexEmbedding.statement graphLookupReadSlots
      (graphLookupReadTag.returningStatement .finish (GraphLookupRead.m label))
  | .finish => halt

/-- Sample on the original graph, decode, and look up the supplied seed addresses on the live result. -/
abbrev steinerUnaryGraphSeedLowCellLookupMachine (h : ℕ) : FinTM2 where
  K := Fin 32
  k₀ := 5
  k₁ := 17
  Γ _ := GraphLookupSymbol
  Λ := GraphLookupLabel
  σ := GraphLookupRegister
  m := graphLookupProgram h
  main := .save
  initialState := graphLookupInitial

/-- The unary lookup positions precede the original graph and its untouched supply of fair bits. -/
def encodeSteinerUnaryGraphSeedLowCellLookup {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (slots : List ℕ) : List SteinerSeedLowCellLookupSymbol :=
  encodeSteinerSeedLowCellLookupAddresses slots++graphLookupDivider::(encodeSteinerUnaryGraphSeedStart graph tape).map Sum.inr

private def graphLookupTrailer (tail : List Bool) : List SteinerGraphSeedStartSymbol :=
  Sum.inl ()::tail.map (fun bit => steinerGraphSeedWordSymbol (some bit))

private def graphLookupRemaining {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (tail : List Bool) : List SteinerGraphSeedStartSymbol :=
  ((encodeSteinerPreparedSeedFields fields).map Sum.inr).drop ((encodeSteinerGraphSeedEarlyWords fields.1).length+1)++
    graphLookupTrailer tail

/-- Return the requested low-first cells and preserve the rest of one successful decode. -/
def steinerGraphSeedLowCellLookupFieldAnswer {w n m : ℕ} (fields : SteinerSeedFieldLists w n m) (tail : List Bool)
    (slots : List ℕ) : List GraphLookupSymbol :=
  steinerSeedLowCellLookupAnswer (fields.1.map steinerSeedValueWord) (graphLookupRemaining fields tail) slots

/-- Successful decoding returns the selected early rows. Both exhaustion frames retain their original meaning. -/
def steinerUnaryGraphSeedLowCellLookupAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (slots : List ℕ) : List SteinerSeedLowCellLookupSymbol :=
  (((readSteinerSeedWithWork (size := steinerBitBudget graph.toFinset h) ⟨_,rfl⟩ steinerBitTapeSource).run tape).map
    (fun ((seed,_),tail) => ((steinerGraphSeedFieldsOfTape h graph seed.toList).map
      (fun fields => steinerGraphSeedLowCellLookupFieldAnswer fields tail slots)).getD ((graphLookupTrailer tail).map Sum.inr))).getD []

theorem steinerUnaryGraphSeedLowCellLookupAnswer_prefix (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (tail : List Bool) (slots : List ℕ) :
    steinerUnaryGraphSeedLowCellLookupAnswer h graph (List.ofFn seed++tail) slots =
      ((steinerGraphSeedFieldsOfTape h graph (List.ofFn seed)).map
        (fun fields => steinerGraphSeedLowCellLookupFieldAnswer fields tail slots)).getD ((graphLookupTrailer tail).map Sum.inr) := by
  rw [steinerUnaryGraphSeedLowCellLookupAnswer,readSteinerSeedWithWork_tape_prefix]
  simp only [Option.map_some,Option.getD_some,Vector.toList_ofFn]

theorem steinerUnaryGraphSeedLowCellLookupAnswer_short (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (slots : List ℕ) (short : tape.length < steinerBitBudget graph.toFinset h) :
    steinerUnaryGraphSeedLowCellLookupAnswer h graph tape slots = [] := by
  rw [steinerUnaryGraphSeedLowCellLookupAnswer,readSteinerSeedWithWork_tape_none _ _ short]
  rfl

private def graphLookupTapes (result saved : List GraphLookupSymbol) (input : List GraphLookupSymbol := []) :
    Fin 32 → List GraphLookupSymbol :=
  fun port => if port = 17 then result else if port = 31 then saved else if port = 5 then input else []

private def graphLookupCfg (h : ℕ) (label : Option GraphLookupLabel) (result saved : List GraphLookupSymbol)
    (input : List GraphLookupSymbol := []) : (steinerUnaryGraphSeedLowCellLookupMachine h).Cfg :=
  ⟨label,graphLookupInitial,graphLookupTapes result saved input⟩

private abbrev GraphLookupRun {h : ℕ} (a b : (steinerUnaryGraphSeedLowCellLookupMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedLowCellLookupMachine h).step a (some b) time

private def graphLookupThen {h : ℕ} {a b c : (steinerUnaryGraphSeedLowCellLookupMachine h).Cfg} {x y : ℕ}
    (first : GraphLookupRun (h := h) a b x) (last : GraphLookupRun (h := h) b c y) : GraphLookupRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem graphLookupAddresses_clean (slots : List ℕ) : graphLookupDivider ∉ encodeSteinerSeedLowCellLookupAddresses slots := by
  intro present
  obtain ⟨symbol,_,same⟩ := List.mem_map.mp present
  cases symbol <;> cases same

private def graphLookupSaved (h : ℕ) (slots : List ℕ) (raw : List SteinerGraphSeedStartSymbol) :
    let query := encodeSteinerSeedLowCellLookupAddresses slots
    GraphLookupRun (h := h) (graphLookupCfg h (some .save) [] [] (query++graphLookupDivider::raw.map Sum.inr))
      (graphLookupCfg h (some graphLookupStartLabel) [] query.reverse (raw.map Sum.inr)) (query.length+1) := by
  dsimp only
  let query := encodeSteinerSeedLowCellLookupAddresses slots
  let graph := raw.map (fun s => (Sum.inr s : GraphLookupSymbol))
  let before := graphLookupTapes [] [] (query++graphLookupDivider::graph)
  have allowed (symbol : GraphLookupSymbol) (member : symbol ∈ query) : graphLookupSave.accept (some symbol) = true := by
    have distinct : symbol ≠ graphLookupDivider := fun same => graphLookupAddresses_clean slots (same ▸ member)
    simp [graphLookupSave,graphLookupTransfer,StackPrefixMove.accept,distinct]
  have run := graphLookupSave.run (host := graphLookupProgram h) rfl query (graphLookupDivider::graph) before rfl allowed rfl
  have ready : graphLookupSave.afterTapes query (graphLookupDivider::graph) before = graphLookupTapes [] query.reverse graph := by
    change Function.update (Function.update before (31 : Fin 32) ([]++query.reverse++[])) 5 graph = _
    rw [List.nil_append,List.append_nil]
    funext port; fin_cases port <;> rfl
  rw [ready] at run
  exact run

private noncomputable def graphLookupSample (h : ℕ) (saved : List GraphLookupSymbol) {raw output : List SteinerGraphSeedStartSymbol}
    {clock : ℕ} (child : TM2OutputsInTime (GraphLookupStart h) raw (some output) clock) :
    GraphLookupRun (h := h) (graphLookupCfg h (some graphLookupStartLabel) [] saved (raw.map Sum.inr))
      (graphLookupCfg h (some .inspect) (output.map Sum.inr) saved) clock := by
  let passive := graphLookupTapes [] saved
  have spare (slot : Fin 31) : passive (graphLookupStartSlots slot) = [] := by
    fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton graphLookupStartSlots graphLookupStartTag .inspect passive spare
    (initList (GraphLookupStart h) raw) 5 raw graphLookupStartLabel graphLookupInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton graphLookupStartSlots graphLookupStartTag .inspect passive spare
    (haltList (GraphLookupStart h) output) 0 output .inspect graphLookupInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run graphLookupStartSlots graphLookupStartTag .inspect passive
    (base := (GraphLookupStart h).m) (host := graphLookupProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  have input : (Function.update passive (graphLookupStartSlots 5) (raw.map graphLookupStartTag.writeSymbol)) =
      graphLookupTapes [] saved (raw.map Sum.inr) := by
    funext port; fin_cases port <;> rfl
  have result : (Function.update passive (graphLookupStartSlots 0) (output.map graphLookupStartTag.writeSymbol)) =
      graphLookupTapes (output.map Sum.inr) saved := by
    funext port; fin_cases port <;> rfl
  rw [input,result] at run
  exact run

private def graphLookupRestored (h : ℕ) (query packet : List GraphLookupSymbol) :
    GraphLookupRun (h := h) (graphLookupCfg h (some .restore) (graphLookupDivider::packet) query.reverse)
      (graphLookupCfg h (some graphLookupReadLabel) (query++graphLookupDivider::packet) []) (query.length+1) := by
  let before := graphLookupTapes (graphLookupDivider::packet) query.reverse
  have run := graphLookupRestore.runAll (host := graphLookupProgram h) rfl query.reverse before rfl rfl
  have after : graphLookupRestore.afterTapes query.reverse [] before = graphLookupTapes (query++graphLookupDivider::packet) [] := by
    change Function.update (Function.update before (17 : Fin 32) ([]++query.reverse.reverse++(graphLookupDivider::packet))) 31 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext port; fin_cases port <;> rfl
  rw [after,List.length_reverse] at run
  exact run

private noncomputable def graphLookupRunRead (h : ℕ) {raw output : List GraphLookupSymbol} {clock : ℕ}
    (child : TM2OutputsInTime GraphLookupRead raw (some output) clock) :
    GraphLookupRun (h := h) (graphLookupCfg h (some graphLookupReadLabel) raw [])
      (graphLookupCfg h none output []) (clock+1) := by
  let empty : Fin 32 → List GraphLookupSymbol := fun _ => []
  have entered := StackIndexEmbedding.mountedReturn_singleton graphLookupReadSlots graphLookupReadTag .finish
    empty (fun _ => rfl) rfl (initList GraphLookupRead raw) 17 raw graphLookupReadLabel graphLookupInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton graphLookupReadSlots graphLookupReadTag .finish
    empty (fun _ => rfl) rfl (haltList GraphLookupRead output) 17 output .finish graphLookupInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run graphLookupReadSlots graphLookupReadTag .finish empty
    (base := GraphLookupRead.m) (host := graphLookupProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  have tapes (word : List GraphLookupSymbol) : Function.update empty (graphLookupReadSlots 17) word = graphLookupTapes word [] := by
    funext port; fin_cases port <;> rfl
  rw [tapes,tapes] at run
  have done : GraphLookupRun (h := h) (graphLookupCfg h (some .finish) output []) (graphLookupCfg h none output []) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  exact graphLookupThen run done

private def graphLookupInspectedEmpty (h : ℕ) (saved : List GraphLookupSymbol) :
    GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) [] saved) (graphLookupCfg h (some .discard) [] saved) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let tapes := graphLookupTapes [] saved
  have empty : tapes 17 = [] := rfl
  change some (TM2.stepAux (graphLookupProgram h .inspect) graphLookupInitial tapes) =
    some ⟨some .discard,graphLookupInitial,tapes⟩
  simp only [graphLookupProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,graphLookupRegister,
    Option.isSome_none,Bool.cond_false,graphLookupNext]
  have same : Function.update tapes 17 [] = tapes := by rw [← empty,Function.update_eq_self]
  rw [same]

private def graphLookupInspectedHead (h : ℕ) (head : GraphLookupSymbol) (packet saved : List GraphLookupSymbol) :
    GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) (head::packet) saved)
      (if head = graphLookupDivider then graphLookupCfg h (some .discard) (head::packet) saved
        else graphLookupCfg h (some .restore) (graphLookupDivider::head::packet) saved) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let tapes := graphLookupTapes (head::packet) saved
  have live : tapes 17 = head::packet := rfl
  have restored : Function.update tapes 17 (head::packet) = tapes := by rw [← live,Function.update_eq_self]
  have marked : Function.update tapes 17 (graphLookupDivider::head::packet) =
      graphLookupTapes (graphLookupDivider::head::packet) saved := by
    funext port; fin_cases port <;> rfl
  change some (TM2.stepAux (graphLookupProgram h .inspect) graphLookupInitial tapes) = _
  by_cases stop : head = graphLookupDivider
  · subst head
    simp only [graphLookupProgram,TM2.stepAux,live,List.head?_cons,List.tail_cons,graphLookupRegister,
      Option.isSome_some,Bool.cond_true,Function.update_self,Option.getD_some,
      decide_true,graphLookupNext,Function.update_idem,restored]
    rfl
  · rw [ite_eq_right stop]
    simp only [graphLookupProgram,TM2.stepAux,live,List.head?_cons,List.tail_cons,graphLookupRegister,
      Option.isSome_some,Bool.cond_true,Function.update_self,Option.getD_some,Option.some.injEq,
      stop,decide_false,Bool.cond_false,graphLookupNext,Function.update_idem,marked]
    rfl

private def graphLookupInspectPacket (h : ℕ) (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (saved : List GraphLookupSymbol) :
    let packet : List GraphLookupSymbol := (encodeSteinerSeedBinaryCells cells++steinerGraphSeedEarlyDivider::suffix).map Sum.inr
    GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) packet saved)
      (graphLookupCfg h (some .restore) (graphLookupDivider::packet) saved) 1 := by
  let bits := encodeSteinerSeedBinaryCells cells
  change GraphLookupRun (h := h) (graphLookupCfg h (some .inspect)
    ((bits++steinerGraphSeedEarlyDivider::suffix).map Sum.inr) saved)
    (graphLookupCfg h (some .restore) (graphLookupDivider::(bits++steinerGraphSeedEarlyDivider::suffix).map Sum.inr) saved) 1
  cases first : bits with
  | nil =>
    have run := graphLookupInspectedHead h (Sum.inr steinerGraphSeedEarlyDivider) (suffix.map Sum.inr) saved
    simpa only [List.nil_append,List.map_cons,ite_eq_right (by decide : (Sum.inr steinerGraphSeedEarlyDivider : GraphLookupSymbol) ≠ graphLookupDivider)] using run
  | cons head rest =>
    have distinct : (Sum.inr head : GraphLookupSymbol) ≠ graphLookupDivider := by
      have present : head ∈ encodeSteinerSeedBinaryCells cells := by
        change head ∈ bits
        rw [first]
        exact List.mem_cons_self
      obtain ⟨word,_,same⟩ := List.mem_map.mp present
      rw [← same]
      intro collision
      cases collision
    have run := graphLookupInspectedHead h (Sum.inr head)
      ((rest++steinerGraphSeedEarlyDivider::suffix).map Sum.inr) saved
    simpa only [List.cons_append,List.map_cons,ite_eq_right distinct] using run

private def graphLookupDiscardRun (h : ℕ) (output saved : List GraphLookupSymbol) :
    GraphLookupRun (h := h) (graphLookupCfg h (some .discard) output saved) (graphLookupCfg h none output []) (saved.length+1) := by
  induction saved with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let tapes := graphLookupTapes output []
    have empty : tapes 31 = [] := rfl
    change some (TM2.stepAux (graphLookupProgram h .discard) graphLookupInitial tapes) =
      some ⟨none,graphLookupInitial,tapes⟩
    simp only [graphLookupProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,graphLookupRegister,
      Option.isSome_none,Bool.cond_false]
    have same : Function.update tapes 31 [] = tapes := by rw [← empty,Function.update_eq_self]
    rw [same]
  | cons value rest ih =>
    have one : GraphLookupRun (h := h) (graphLookupCfg h (some .discard) output (value::rest))
        (graphLookupCfg h (some .discard) output rest) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      let tapes := graphLookupTapes output (value::rest)
      have exactTape : tapes 31 = value::rest := rfl
      have popped : Function.update tapes (31 : Fin 32) rest = graphLookupTapes output rest := by
        funext port; fin_cases port <;> rfl
      change some (TM2.stepAux (graphLookupProgram h .discard) graphLookupInitial tapes) =
        some ⟨some .discard,graphLookupInitial,graphLookupTapes output rest⟩
      simp only [graphLookupProgram,TM2.stepAux,exactTape,List.head?_cons,List.tail_cons,graphLookupRegister,
        Option.isSome_some,Bool.cond_true,graphLookupNext,popped]
    simpa only [List.length_cons,Nat.add_comm 1] using graphLookupThen one ih

private def graphLookupFinishEmpty (h : ℕ) (saved : List GraphLookupSymbol) :
    GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) [] saved) (graphLookupCfg h none [] []) (saved.length+2) := by
  simpa only [Nat.add_comm 1,Nat.add_assoc] using graphLookupThen (graphLookupInspectedEmpty h saved) (graphLookupDiscardRun h [] saved)

private def graphLookupFinishRejected (h : ℕ) (tail : List Bool) (saved : List GraphLookupSymbol) :
    let word : List GraphLookupSymbol := (graphLookupTrailer tail).map Sum.inr
    GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) word saved) (graphLookupCfg h none word []) (saved.length+2) := by
  let rest : List GraphLookupSymbol := (tail.map fun bit => steinerGraphSeedWordSymbol (some bit)).map Sum.inr
  have inspected := graphLookupInspectedHead h graphLookupDivider rest saved
  change GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) (graphLookupDivider::rest) saved)
    (graphLookupCfg h none (graphLookupDivider::rest) []) (saved.length+2)
  simpa only [Nat.add_comm 1,Nat.add_assoc] using graphLookupThen inspected (graphLookupDiscardRun h (graphLookupDivider::rest) saved)

private noncomputable def graphLookupFinishDecoded (h : ℕ) (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (slots : List ℕ) :
    let query := encodeSteinerSeedLowCellLookupAddresses slots
    let packet : List GraphLookupSymbol := (encodeSteinerSeedBinaryCells cells++steinerGraphSeedEarlyDivider::suffix).map Sum.inr
    GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) packet query.reverse)
      (graphLookupCfg h none (steinerSeedLowCellLookupAnswer cells suffix slots) [])
      (query.length+3+steinerSeedLowCellLookupClock.eval (encodeSteinerSeedLowCellLookup cells suffix slots).length) := by
  let query := encodeSteinerSeedLowCellLookupAddresses slots
  let packet : List GraphLookupSymbol := (encodeSteinerSeedBinaryCells cells++steinerGraphSeedEarlyDivider::suffix).map Sum.inr
  let raw := encodeSteinerSeedLowCellLookup cells suffix slots
  have inspected := graphLookupInspectPacket h cells suffix query.reverse
  have restored := graphLookupRestored h query packet
  have same : query++graphLookupDivider::packet = raw := (encodeSteinerSeedLowCellLookup_packet cells suffix slots).symm
  rw [same] at restored
  have called := graphLookupRunRead h (steinerSeedLowCellLookupMachine_run cells suffix slots)
  have run := graphLookupThen (graphLookupThen inspected restored) called
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(query.length+1)+(steinerSeedLowCellLookupClock.eval raw.length+1) ≤
    query.length+3+steinerSeedLowCellLookupClock.eval raw.length
  omega

private theorem graphLookupPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

/-- The live decoded packet and address field fit the lookup input at fixed height. -/
noncomputable def steinerUnaryGraphSeedLowCellLookupInputFrame (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+steinerUnaryGraphSeedLowCellsFrame h

/-- The clock composes the original startup and lookup on the resulting native packet. -/
noncomputable def steinerUnaryGraphSeedLowCellLookupClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedLowCellsClock h+
    steinerSeedLowCellLookupClock.comp (steinerUnaryGraphSeedLowCellLookupInputFrame h)+Polynomial.C 2*Polynomial.X+Polynomial.C 4

private theorem graphLookupClock_eval (h X : ℕ) : (steinerUnaryGraphSeedLowCellLookupClock h).eval X =
    (steinerUnaryGraphSeedLowCellsClock h).eval X+
      steinerSeedLowCellLookupClock.eval (X+(steinerUnaryGraphSeedLowCellsFrame h).eval X)+2*X+4 := by
  simp only [steinerUnaryGraphSeedLowCellLookupClock,steinerUnaryGraphSeedLowCellLookupInputFrame,
    Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

private def graphLookupPrefix (size : ℕ) (tape : List Bool) (fits : size ≤ tape.length) :
    Σ seed : Fin size → Bool, {tail : List Bool // tape = List.ofFn seed++tail} := by
  let saved := tape.take size
  have length : saved.length = size := by simp [saved,Nat.min_eq_left fits]
  let seed (i : Fin size) := saved.get (Fin.cast length.symm i)
  have exactWord : List.ofFn seed = saved := by
    apply List.ext_getElem
    · simp [length]
    · intro i i₁ i₂
      simp only [List.getElem_ofFn,seed,List.get_eq_getElem,Fin.val_cast]
  exact ⟨seed,tape.drop size,by rw [exactWord,List.take_append_drop]⟩

private theorem graphLookupInput_length {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (slots : List ℕ) :
    (encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots).length =
      (encodeSteinerSeedLowCellLookupAddresses slots).length+(encodeSteinerUnaryGraphSeedStart graph tape).length+1 := by
  simp only [encodeSteinerUnaryGraphSeedLowCellLookup,List.length_append,List.length_cons,List.length_map]
  omega

private theorem graphLookupPrepared_length (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (slots : List ℕ) : (encodeSteinerSeedLowCellLookup cells suffix slots).length =
      (encodeSteinerSeedLowCellLookupAddresses slots).length+(encodeSteinerSeedBinaryCells cells++steinerGraphSeedEarlyDivider::suffix).length+1 := by
  rw [encodeSteinerSeedLowCellLookup_packet]
  simp only [List.length_append,List.length_cons,List.length_map]
  omega

private theorem graphLookupPreparedBound (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (tail : List Bool) (slots : List ℕ)
    (fields : SteinerSeedFieldLists ((forestScale graph.toFinset h).log2+1) (Fintype.card (Fin n)) graph.toFinset.card)
    (decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = some fields) :
    (encodeSteinerSeedLowCellLookup (fields.1.map steinerSeedValueWord) (graphLookupRemaining fields tail) slots).length ≤
      (steinerUnaryGraphSeedLowCellLookupInputFrame h).eval (encodeSteinerUnaryGraphSeedLowCellLookup graph (List.ofFn seed++tail) slots).length := by
  let tape := List.ofFn seed++tail
  let X := (encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots).length
  let raw := (encodeSteinerUnaryGraphSeedStart graph tape).length
  let packet := encodeSteinerGraphSeedLowCellsPacket fields (graphLookupTrailer tail)
  have layout : X = (encodeSteinerSeedLowCellLookupAddresses slots).length+raw+1 := graphLookupInput_length graph tape slots
  have rawFits : raw ≤ X := by omega
  have projection := steinerUnaryGraphSeedLowCellsAnswer_prefix h graph seed tail
  rw [decoded,Option.map_some,Option.getD_some] at projection
  have packetFits : (steinerUnaryGraphSeedLowCellsAnswer h graph tape).length ≤ (steinerUnaryGraphSeedLowCellsFrame h).eval X :=
    (steinerUnaryGraphSeedLowCellsAnswer_length_le h graph tape).trans (graphLookupPolyMono _ rawFits)
  change steinerUnaryGraphSeedLowCellsAnswer h graph tape = packet at projection
  rw [projection] at packetFits
  have framed := graphLookupPrepared_length (fields.1.map steinerSeedValueWord) (graphLookupRemaining fields tail) slots
  change (encodeSteinerSeedLowCellLookup (fields.1.map steinerSeedValueWord) (graphLookupRemaining fields tail) slots).length =
    (encodeSteinerSeedLowCellLookupAddresses slots).length+packet.length+1 at framed
  change _ ≤ (steinerUnaryGraphSeedLowCellLookupInputFrame h).eval X
  simp only [steinerUnaryGraphSeedLowCellLookupInputFrame,Polynomial.eval_add,Polynomial.eval_X]
  omega

private noncomputable def graphLookupExec (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (slots : List ℕ) :
    let raw := encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots
    let result := steinerUnaryGraphSeedLowCellLookupAnswer h graph tape slots
    GraphLookupRun (h := h) (graphLookupCfg h (some .save) [] [] raw) (graphLookupCfg h none result [])
      ((steinerUnaryGraphSeedLowCellLookupClock h).eval raw.length) := by
  let query := encodeSteinerSeedLowCellLookupAddresses slots
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let X := (encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots).length
  let sampled := steinerUnaryGraphSeedLowCellsAnswer h graph tape
  have inputLength : X = query.length+raw.length+1 := graphLookupInput_length graph tape slots
  have saved := graphLookupSaved h slots raw
  have opened := graphLookupSample h query.reverse (steinerUnaryGraphSeedLowCellsMachine_run h graph tape)
  have started := graphLookupThen saved opened
  have rawFits : raw.length ≤ X := by omega
  have startedFits : (steinerUnaryGraphSeedLowCellsClock h).eval raw.length ≤ (steinerUnaryGraphSeedLowCellsClock h).eval X :=
    graphLookupPolyMono _ rawFits
  change GraphLookupRun (h := h) (graphLookupCfg h (some .save) [] [] (query++graphLookupDivider::raw.map Sum.inr))
    (graphLookupCfg h (some .inspect) (sampled.map Sum.inr) query.reverse)
    (query.length+1+(steinerUnaryGraphSeedLowCellsClock h).eval raw.length) at started
  change GraphLookupRun (h := h) (graphLookupCfg h (some .save) [] [] (query++graphLookupDivider::raw.map Sum.inr))
    (graphLookupCfg h none (steinerUnaryGraphSeedLowCellLookupAnswer h graph tape slots) [])
    ((steinerUnaryGraphSeedLowCellLookupClock h).eval X)
  rw [graphLookupClock_eval]
  by_cases short : tape.length < steinerBitBudget graph.toFinset h
  · have exhausted : sampled = [] := steinerUnaryGraphSeedLowCellsAnswer_short h graph tape short
    rw [exhausted,List.map_nil] at started
    rw [steinerUnaryGraphSeedLowCellLookupAnswer_short h graph tape slots short]
    have all := graphLookupThen started (graphLookupFinishEmpty h query.reverse)
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    simp only [List.length_reverse]
    omega
  · obtain ⟨seed,tail,rfl⟩ := graphLookupPrefix (steinerBitBudget graph.toFinset h) tape (Nat.le_of_not_gt short)
    rw [steinerUnaryGraphSeedLowCellLookupAnswer_prefix]
    have exactPacket := steinerUnaryGraphSeedLowCellsAnswer_prefix h graph seed tail
    change sampled = _ at exactPacket
    cases decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) with
    | none =>
      rw [decoded] at exactPacket
      simp only [Option.map_none,Option.getD_none] at exactPacket ⊢
      rw [exactPacket] at started
      have all := graphLookupThen started (graphLookupFinishRejected h tail query.reverse)
      refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
      simp only [List.length_reverse]
      omega
    | some fields =>
      rw [decoded] at exactPacket
      simp only [Option.map_some,Option.getD_some] at exactPacket ⊢
      let cells := fields.1.map steinerSeedValueWord
      let suffix := graphLookupRemaining fields tail
      let packed := encodeSteinerSeedBinaryCells cells++steinerGraphSeedEarlyDivider::suffix
      let prepared := encodeSteinerSeedLowCellLookup cells suffix slots
      change sampled = packed at exactPacket
      rw [exactPacket] at started
      have fits := graphLookupPreparedBound h graph seed tail slots fields decoded
      change prepared.length ≤ (steinerUnaryGraphSeedLowCellLookupInputFrame h).eval X at fits
      simp only [steinerUnaryGraphSeedLowCellLookupInputFrame,Polynomial.eval_add,Polynomial.eval_X] at fits
      have readFits : steinerSeedLowCellLookupClock.eval prepared.length ≤
          steinerSeedLowCellLookupClock.eval (X+(steinerUnaryGraphSeedLowCellsFrame h).eval X) := graphLookupPolyMono _ fits
      have finish := graphLookupFinishDecoded h cells suffix slots
      change GraphLookupRun (h := h) (graphLookupCfg h (some .inspect) (packed.map Sum.inr) query.reverse)
        (graphLookupCfg h none (steinerGraphSeedLowCellLookupFieldAnswer fields tail slots) [])
        (query.length+3+steinerSeedLowCellLookupClock.eval prepared.length) at finish
      have all := graphLookupThen started finish
      exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

/-- From the original graph and supplied tape, read the requested seed cells in polynomial time at fixed height. -/
noncomputable def steinerUnaryGraphSeedLowCellLookupMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (slots : List ℕ) :
    let raw := encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots
    TM2OutputsInTime (steinerUnaryGraphSeedLowCellLookupMachine h) raw
      (some (steinerUnaryGraphSeedLowCellLookupAnswer h graph tape slots))
      ((steinerUnaryGraphSeedLowCellLookupClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots
  let result := steinerUnaryGraphSeedLowCellLookupAnswer h graph tape slots
  have started : graphLookupCfg h (some .save) [] [] raw = initList (steinerUnaryGraphSeedLowCellLookupMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some GraphLookupLabel.save) graphLookupInitial)
    funext port; fin_cases port <;> rfl
  have finished : graphLookupCfg h none result [] = haltList (steinerUnaryGraphSeedLowCellLookupMachine h) result := by
    apply congrArg (TM2.Cfg.mk none graphLookupInitial)
    funext port; fin_cases port <;> rfl
  have run := graphLookupExec h graph tape slots
  change GraphLookupRun (h := h) (graphLookupCfg h (some .save) [] [] raw)
    (graphLookupCfg h none result []) ((steinerUnaryGraphSeedLowCellLookupClock h).eval raw.length) at run
  rw [started,finished] at run
  exact run

noncomputable def steinerUnaryGraphSeedLowCellLookupMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool × List ℕ =>
        encodeSteinerUnaryGraphSeedLowCellLookup input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryGraphSeedLowCellLookupAnswer h input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryGraphSeedLowCellLookupMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedLowCellLookupClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryGraphSeedLowCellLookupMachine_run h input.2.1 input.2.2.1 input.2.2.2

/-- The result frame includes the queried words or the original exhaustion response. -/
noncomputable def steinerUnaryGraphSeedLowCellLookupFrame (h : ℕ) : Polynomial ℕ :=
  steinerSeedLowCellLookupFrame.comp (steinerUnaryGraphSeedLowCellLookupInputFrame h)+steinerUnaryGraphSeedLowCellsFrame h

theorem steinerUnaryGraphSeedLowCellLookupAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (slots : List ℕ) : (steinerUnaryGraphSeedLowCellLookupAnswer h graph tape slots).length ≤
      (steinerUnaryGraphSeedLowCellLookupFrame h).eval (encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots).length := by
  by_cases short : tape.length < steinerBitBudget graph.toFinset h
  · rw [steinerUnaryGraphSeedLowCellLookupAnswer_short h graph tape slots short]
    exact Nat.zero_le _
  · obtain ⟨seed,tail,rfl⟩ := graphLookupPrefix (steinerBitBudget graph.toFinset h) tape (Nat.le_of_not_gt short)
    let tape := List.ofFn seed++tail
    let X := (encodeSteinerUnaryGraphSeedLowCellLookup graph tape slots).length
    let raw := (encodeSteinerUnaryGraphSeedStart graph tape).length
    have layout : X = (encodeSteinerSeedLowCellLookupAddresses slots).length+raw+1 := graphLookupInput_length graph tape slots
    have rawFits : raw ≤ X := by omega
    change (steinerUnaryGraphSeedLowCellLookupAnswer h graph (List.ofFn seed++tail) slots).length ≤
      (steinerUnaryGraphSeedLowCellLookupFrame h).eval X
    rw [steinerUnaryGraphSeedLowCellLookupAnswer_prefix]
    simp only [steinerUnaryGraphSeedLowCellLookupFrame,Polynomial.eval_comp,Polynomial.eval_add]
    cases decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) with
    | none =>
      have projection := steinerUnaryGraphSeedLowCellsAnswer_prefix h graph seed tail
      rw [decoded,Option.map_none,Option.getD_none] at projection
      have fits : (steinerUnaryGraphSeedLowCellsAnswer h graph tape).length ≤ (steinerUnaryGraphSeedLowCellsFrame h).eval X :=
        (steinerUnaryGraphSeedLowCellsAnswer_length_le h graph tape).trans (graphLookupPolyMono _ rawFits)
      change steinerUnaryGraphSeedLowCellsAnswer h graph tape = graphLookupTrailer tail at projection
      rw [projection] at fits
      simp only [Option.map_none,Option.getD_none,List.length_map]
      omega
    | some fields =>
      have prepared := graphLookupPreparedBound h graph seed tail slots fields decoded
      have returned := steinerSeedLowCellLookupAnswer_length_le (fields.1.map steinerSeedValueWord)
        (graphLookupRemaining fields tail) slots
      have fits : (steinerGraphSeedLowCellLookupFieldAnswer fields tail slots).length ≤
          steinerSeedLowCellLookupFrame.eval ((steinerUnaryGraphSeedLowCellLookupInputFrame h).eval X) :=
        returned.trans (graphLookupPolyMono _ prepared)
      simp only [Option.map_some,Option.getD_some]
      omega

/-- The queries use the projected fields of the original typed seed decoder. -/
theorem steinerUnaryGraphSeedLowCellLookupAnswer_source (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coordinates : EarlySeedCoordinate graph.toFinset h ≃ Fin (Fintype.card (EarlySeedCoordinate graph.toFinset h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : graph.toFinset ≃ Fin graph.toFinset.card)
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (tail : List Bool) (slots : List ℕ) :
    steinerUnaryGraphSeedLowCellLookupAnswer h graph (List.ofFn seed++tail) slots =
      ((decodeCompleteSteinerSeed graph.toFinset h coordinates vertices arcs (List.ofFn seed)).map
        (fun decoded => steinerGraphSeedLowCellLookupFieldAnswer
          (completeSteinerSeedFieldLists graph.toFinset h coordinates vertices arcs decoded) tail slots)).getD
        ((graphLookupTrailer tail).map Sum.inr) := by
  rw [steinerUnaryGraphSeedLowCellLookupAnswer_prefix,
    ← steinerGraphSeedFieldsOfTape_source h graph coordinates vertices arcs,Option.map_map]
  rfl

end OnlineReachabilityPreservers
