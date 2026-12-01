import OnlineReachabilityPreservers.SteinerUnaryPreparedSuccessorMachine

/-! Try the purchased adjacency first, and consult the full graph only when no old edge is eligible. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PreparedPriorityArc (n : ℕ) := Fin n × Fin n
private abbrev PreparedPrioritySymbol := SteinerGraphSeedStartSymbol
private abbrev PreparedPriorityWord := List PreparedPrioritySymbol
private abbrev PreparedPriorityChild := steinerUnaryPreparedSuccessorMachine
private def preparedPriorityAbsent : PreparedPrioritySymbol := steinerGraphSeedWordSymbol (some false)

private instance : DecidableEq PreparedPrioritySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PreparedPrioritySymbol := PreparedPriorityChild.Γk₀Fin
private instance : Fintype PreparedPriorityChild.Λ := PreparedPriorityChild.ΛFin
private instance : Fintype PreparedPriorityChild.σ := PreparedPriorityChild.σFin

private inductive PreparedPriorityLabel where
  | copy (full bits : Bool)
  | restore (full bits : Bool)
  | move (full bits : Bool)
  | search (full : Bool) (state : PreparedPriorityChild.Λ)
  | inspect | finish
  deriving Fintype

private abbrev PreparedPriorityRegister := Option PreparedPrioritySymbol × PreparedPriorityChild.σ
private abbrev PreparedPriorityCode := StackMachineTag.Program (Fin 19) PreparedPrioritySymbol
  PreparedPriorityLabel PreparedPriorityRegister
private def preparedPriorityInitial : PreparedPriorityRegister := (none,PreparedPriorityChild.initialState)
private def preparedPriorityRecord (seen : Option PreparedPrioritySymbol) : PreparedPriorityRegister :=
  (seen,PreparedPriorityChild.initialState)

private def preparedPriorityCopy (full bits : Bool) : StackWordCopy (Fin 19) PreparedPrioritySymbol
    PreparedPriorityLabel PreparedPriorityRegister where
  source := if bits then 16 else 15
  scratch := 18
  destination := 17
  source_scratch := by cases bits <;> decide
  source_destination := by cases bits <;> decide
  scratch_destination := by decide
  scan := .copy full bits
  restore := .restore full bits
  after := some (.move full bits)
  initial := preparedPriorityInitial
  record := preparedPriorityRecord
  read := Prod.fst
  read_record _ := rfl

private def preparedPriorityMove (full bits : Bool) : StackPrefixMove (Fin 19) PreparedPrioritySymbol
    PreparedPriorityLabel PreparedPriorityRegister where
  source := 17
  destination := if bits then 12 else 0
  apart := by cases bits <;> decide
  delimiter := none
  insert := []
  again := .move full bits
  after := some (if bits then .search full PreparedPriorityChild.main else .copy full true)
  initial := preparedPriorityInitial
  record := preparedPriorityRecord
  read := Prod.fst
  read_record _ := rfl

private def preparedPriorityPorts (full : Bool) (i : Fin 14) : Fin 19 :=
  if full && decide (i=8) then 14 else ⟨i.val,i.isLt.trans (by decide)⟩
private def preparedPrioritySlots (full : Bool) : Fin 14 ↪ Fin 19 where
  toFun := preparedPriorityPorts full
  inj' := by
    change ∀ i j : Fin 14, preparedPriorityPorts full i=preparedPriorityPorts full j → i=j
    cases full <;> decide

private def preparedPriorityTag (full : Bool) : StackMachineTag PreparedPrioritySymbol PreparedPrioritySymbol
    PreparedPriorityChild.Λ PreparedPriorityLabel PreparedPriorityChild.σ PreparedPriorityRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .search full
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedPriorityNext (full : Bool) : PreparedPriorityLabel :=
  if full then .finish else .inspect

private def preparedPriorityProgram : PreparedPriorityLabel → PreparedPriorityCode
  | .copy full bits => (preparedPriorityCopy full bits).scanCode
  | .restore full bits => (preparedPriorityCopy full bits).restorePart.code
  | .move full bits => (preparedPriorityMove full bits).code
  | .search full state => StackIndexEmbedding.statement (preparedPrioritySlots full) <|
      (preparedPriorityTag full).returningStatement (preparedPriorityNext full) (PreparedPriorityChild.m state)
  | .inspect =>
      peek 13 (fun _ seen => preparedPriorityRecord seen) <|
        branch (fun reg => decide (reg.1=some preparedPriorityAbsent))
          (pop 13 (fun _ _ => preparedPriorityInitial) (goto fun _ => .copy true false))
          (load (fun _ => preparedPriorityInitial) halt)
  | .finish => halt

/-- Run the old-edge search first, falling back only after a genuine absent result. -/
abbrev steinerUnaryPreparedPriorityMachine : FinTM2 where
  K := Fin 19
  k₀ := 8
  k₁ := 13
  Γ _ := PreparedPrioritySymbol
  Λ := PreparedPriorityLabel
  σ := PreparedPriorityRegister
  m := preparedPriorityProgram
  main := .copy false false
  initialState := preparedPriorityInitial

private abbrev PreparedPriorityHost := steinerUnaryPreparedPriorityMachine
private abbrev PreparedPriorityTapes := Fin 19 → PreparedPriorityWord
private structure PreparedPriorityFields where
  old : PreparedPriorityWord := []
  full : PreparedPriorityWord := []
  source : PreparedPriorityWord := []
  ranks : PreparedPriorityWord := []
  reach : PreparedPriorityWord := []
  candidates : PreparedPriorityWord := []
  flags : PreparedPriorityWord := []
  selected : PreparedPriorityWord := []
  reversed : PreparedPriorityWord := []
private def preparedPriorityTapes (f : PreparedPriorityFields) : PreparedPriorityTapes :=
  fun p => if p=0 then f.candidates else if p=8 then f.old else if p=11 then f.source else if p=12 then f.flags
    else if p=13 then f.selected else if p=14 then f.full else if p=15 then f.ranks else if p=16 then f.reach
    else if p=17 then f.reversed else []
private def preparedPriorityCfg (label : Option PreparedPriorityLabel) (f : PreparedPriorityFields) : PreparedPriorityHost.Cfg :=
  ⟨label,preparedPriorityInitial,preparedPriorityTapes f⟩
private abbrev PreparedPriorityRun (first last : PreparedPriorityHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PreparedPriorityHost.step first (some last) ticks

/-- The input retains both adjacency words, the current vertex and the full candidate and reachability archives. -/
def steinerUnaryPreparedPriorityStart (old full source ranks reach : PreparedPriorityWord) :
    PreparedPriorityHost.Cfg :=
  preparedPriorityCfg (some (.copy false false)) {old,full,source,ranks,reach}

/-- The chosen rank is returned with all five shared input words intact. -/
def steinerUnaryPreparedPriorityHalted (old full source ranks reach selected : PreparedPriorityWord) :
    PreparedPriorityHost.Cfg :=
  preparedPriorityCfg none {old,full,source,ranks,reach,selected}

private def preparedPriorityOne {first last : PreparedPriorityHost.Cfg} (step : PreparedPriorityHost.step first=some last) :
    PreparedPriorityRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def preparedPriorityThen {first middle last : PreparedPriorityHost.Cfg} {x y : ℕ}
    (before : PreparedPriorityRun first middle x) (after : PreparedPriorityRun middle last y) :
    PreparedPriorityRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem preparedPrioritySetSelected (f : PreparedPriorityFields) (word : PreparedPriorityWord) :
    Function.update (preparedPriorityTapes f) 13 word = preparedPriorityTapes {f with selected := word} := by
  funext p
  by_cases same : p=13
  · subst p
    rfl
  · simp [preparedPriorityTapes,same]

private def preparedPriorityClone (full bits : Bool) (f : PreparedPriorityFields) (empty : f.reversed=[]) :
    let word := if bits then f.reach else f.ranks
    let done := if bits then {f with flags := word++f.flags,reversed := []}
      else {f with candidates := word++f.candidates,reversed := []}
    PreparedPriorityRun (preparedPriorityCfg (some (.copy full bits)) f)
      (preparedPriorityCfg (preparedPriorityMove full bits).after done) (3*word.length+3) := by
  intro word done
  let first := preparedPriorityCopy full bits
  let second := preparedPriorityMove full bits
  let stashed : PreparedPriorityFields := {f with reversed := word.reverse}
  have atSource : preparedPriorityTapes f first.source=word := by cases bits <;> rfl
  have copy := first.run (host := preparedPriorityProgram) rfl rfl word (preparedPriorityTapes f) atSource rfl
  have copiedTape :
      Function.update (preparedPriorityTapes f) 17 (word.reverse++f.reversed)=preparedPriorityTapes stashed := by
    rw [empty,List.append_nil]
    funext p
    fin_cases p <;> rfl
  change PreparedPriorityRun (preparedPriorityCfg (some (.copy full bits)) f)
    ⟨some (.move full bits),preparedPriorityInitial,Function.update (preparedPriorityTapes f) 17 (word.reverse++f.reversed)⟩
    (2*word.length+2) at copy
  rw [copiedTape] at copy
  have rest := second.runAll (host := preparedPriorityProgram) rfl word.reverse (preparedPriorityTapes stashed) rfl rfl
  have bounds : word.reverse.length=word.length := List.length_reverse
  have shape : second.afterTapes word.reverse [] (preparedPriorityTapes stashed) = preparedPriorityTapes done := by
    simp only [StackPrefixMove.afterTapes,List.reverse_reverse,List.tail_nil]
    funext p
    cases bits <;> fin_cases p <;> rfl
  change PreparedPriorityRun (preparedPriorityCfg (some (.move full bits)) stashed)
    ⟨second.after,preparedPriorityInitial,second.afterTapes word.reverse [] (preparedPriorityTapes stashed)⟩
    (word.reverse.length+1) at rest
  rw [shape,bounds] at rest
  have all := preparedPriorityThen copy rest
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def preparedPriorityFrame (full : Bool) (old graph key ranks reach : PreparedPriorityWord) :
    let base : PreparedPriorityFields := {old,full := graph,source := key,ranks,reach}
    PreparedPriorityRun (preparedPriorityCfg (some (.copy full false)) base)
      (preparedPriorityCfg (some (.search full PreparedPriorityChild.main)) {base with candidates := ranks,flags := reach})
      (3*ranks.length+3*reach.length+6) := by
  intro base
  have first := preparedPriorityClone full false base rfl
  have second := preparedPriorityClone full true {base with candidates := ranks} rfl
  change PreparedPriorityRun (preparedPriorityCfg (some (.copy full false)) base)
    (preparedPriorityCfg (some (.copy full true)) {base with candidates := ranks++[]}) (3*ranks.length+3) at first
  rw [List.append_nil] at first
  change PreparedPriorityRun (preparedPriorityCfg (some (.copy full true)) {base with candidates := ranks})
    (preparedPriorityCfg (some (.search full PreparedPriorityChild.main))
      {base with candidates := ranks,flags := reach++[]}) (3*reach.length+3) at second
  rw [List.append_nil] at second
  have all := preparedPriorityThen first second
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def preparedPriorityExtra (full : Bool) (f : PreparedPriorityFields) : PreparedPriorityTapes :=
  preparedPriorityTapes
    { old := if full then f.old else []
      full := if full then [] else f.full
      ranks := f.ranks
      reach := f.reach }
private theorem preparedPriorityChildTapes (full : Bool) (f : PreparedPriorityFields) (t : Fin 14 → PreparedPriorityWord)
    (active : ∀ i, t i=preparedPriorityTapes f (preparedPrioritySlots full i)) (empty : f.reversed=[]) :
    StackIndexEmbedding.tapesAt (preparedPrioritySlots full) (fun i => (t i).map id) (preparedPriorityExtra full f) =
      preparedPriorityTapes f := by
  funext p
  by_cases used : ∃ i, preparedPrioritySlots full i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 14) : preparedPrioritySlots full i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    cases full
    · have noOld : p≠8 := (outside 8).symm
      simp only [preparedPriorityExtra,preparedPriorityTapes,show p≠0 from (outside 0).symm,
        show p≠11 from (outside 11).symm,show p≠12 from (outside 12).symm,show p≠13 from (outside 13).symm,
        noOld,ite_false,Bool.false_eq_true,empty,ite_self]
    · have noFull : p≠14 := (outside 8).symm
      simp only [preparedPriorityExtra,preparedPriorityTapes,show p≠0 from (outside 0).symm,
        show p≠11 from (outside 11).symm,show p≠12 from (outside 12).symm,show p≠13 from (outside 13).symm,
        noFull,ite_false,ite_true,empty,ite_self]

private noncomputable def preparedPrioritySearch {n : ℕ} (full : Bool) (graph old : List (PreparedPriorityArc n))
    (source target : Fin n) :
    let oldWord := encodeSteinerUnaryCutRowStream old
    let fullWord := encodeSteinerUnaryCutRowStream graph
    let arcs := if full then graph else old
    let adjacency := if full then fullWord else oldWord
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let selected := encodeSteinerUnaryFirstAlignedFlagRank
      ((steinerUnaryLeastSuccessor arcs.toFinset (reaches graph.toFinset target) source).map Fin.val)
    let base : PreparedPriorityFields := {old := oldWord,full := fullWord,source := key,ranks,reach}
    PreparedPriorityRun (preparedPriorityCfg (some (.search full PreparedPriorityChild.main))
        {base with candidates := ranks,flags := reach})
      (preparedPriorityCfg (some (preparedPriorityNext full)) {base with selected})
      (steinerUnaryPreparedSuccessorClock.eval (adjacency.length+ranks.length+key.length)) := by
  intro oldWord fullWord arcs adjacency ranks key reach selected base
  let first := steinerUnaryPreparedSuccessorStart ranks adjacency key reach
  let last := steinerUnaryPreparedSuccessorHalted adjacency key selected
  let extra := preparedPriorityExtra full base
  let mount := StackIndexEmbedding.mountedReturn (preparedPrioritySlots full) (preparedPriorityTag full)
    (preparedPriorityNext full) extra
  have native := StackIndexEmbedding.mountedReturn_run (preparedPrioritySlots full) (preparedPriorityTag full)
    (preparedPriorityNext full) extra (base := PreparedPriorityChild.m) (host := preparedPriorityProgram) (fun _ => rfl)
    (steinerUnaryPreparedSuccessorMachine_run graph arcs source target)
  have packed : encodeSteinerUnaryCutRowStream arcs = adjacency := by cases full <;> rfl
  change PreparedPriorityRun (StackIndexEmbedding.mountedReturn (preparedPrioritySlots full) (preparedPriorityTag full)
    (preparedPriorityNext full) extra (steinerUnaryPreparedSuccessorStart ranks (encodeSteinerUnaryCutRowStream arcs) key reach))
    (StackIndexEmbedding.mountedReturn (preparedPrioritySlots full) (preparedPriorityTag full)
      (preparedPriorityNext full) extra (steinerUnaryPreparedSuccessorHalted (encodeSteinerUnaryCutRowStream arcs) key selected))
    (steinerUnaryPreparedSuccessorClock.eval ((encodeSteinerUnaryCutRowStream arcs).length+ranks.length+key.length)) at native
  rw [packed] at native
  have entered : mount first = preparedPriorityCfg (some (.search full PreparedPriorityChild.main))
      {base with candidates := ranks,flags := reach} := by
    apply congrArg (fun t : PreparedPriorityTapes =>
      (⟨some (.search full PreparedPriorityChild.main),preparedPriorityInitial,t⟩ : PreparedPriorityHost.Cfg))
    apply preparedPriorityChildTapes full {base with candidates := ranks,flags := reach} first.stk
    · intro i
      cases full <;> fin_cases i <;> rfl
    · rfl
  have returned : mount last = preparedPriorityCfg (some (preparedPriorityNext full)) {base with selected} := by
    apply congrArg (fun t : PreparedPriorityTapes =>
      (⟨some (preparedPriorityNext full),preparedPriorityInitial,t⟩ : PreparedPriorityHost.Cfg))
    apply preparedPriorityChildTapes full {base with selected} last.stk
    · intro i
      cases full <;> fin_cases i <;> rfl
    · rfl
  change PreparedPriorityRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private def preparedPriorityCheckMissing (f : PreparedPriorityFields) :
    PreparedPriorityRun (preparedPriorityCfg (some .inspect) {f with selected := [preparedPriorityAbsent]})
      (preparedPriorityCfg (some (.copy true false)) {f with selected := []}) 1 := by
  apply preparedPriorityOne
  change some (⟨some (.copy true false),preparedPriorityInitial,Function.update
    (preparedPriorityTapes {f with selected := [preparedPriorityAbsent]}) 13 []⟩ : PreparedPriorityHost.Cfg) = _
  rw [preparedPrioritySetSelected]
  rfl

private def preparedPriorityKeep (f : PreparedPriorityFields) (index : ℕ) :
    PreparedPriorityRun (preparedPriorityCfg (some .inspect) {f with selected := encodeSteinerUnaryFirstAlignedFlagRank (some index)})
      (preparedPriorityCfg none {f with selected := encodeSteinerUnaryFirstAlignedFlagRank (some index)}) 1 := by
  apply preparedPriorityOne
  cases index <;> rfl

private theorem preparedPriorityClockMono {x y : ℕ} (fits : x≤y) :
    steinerUnaryPreparedSuccessorClock.eval x ≤ steinerUnaryPreparedSuccessorClock.eval y := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound at most two searches and the copies of the prepared candidate and reachability words. -/
noncomputable def steinerUnaryPreparedPriorityClock : Polynomial ℕ :=
  Polynomial.C 2*steinerUnaryPreparedSuccessorClock+Polynomial.C 6*Polynomial.X+Polynomial.C 14

/-- The actual old-first program returns exactly the successor used by the formal priority rule. -/
noncomputable def steinerUnaryPreparedPriorityMachine_run {n : ℕ} (graph old : List (PreparedPriorityArc n))
    (source target : Fin n) :
    let oldWord := encodeSteinerUnaryCutRowStream old
    let fullWord := encodeSteinerUnaryCutRowStream graph
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let answer := (nextVertex graph.toFinset old.toFinset (reaches graph.toFinset target) source).map Fin.val
    let size := oldWord.length+fullWord.length+ranks.length+key.length+reach.length
    PreparedPriorityRun (steinerUnaryPreparedPriorityStart oldWord fullWord key ranks reach)
      (steinerUnaryPreparedPriorityHalted oldWord fullWord key ranks reach (encodeSteinerUnaryFirstAlignedFlagRank answer))
      (steinerUnaryPreparedPriorityClock.eval size) := by
  intro oldWord fullWord ranks key reach answer size
  let eligible := reaches graph.toFinset target
  let base : PreparedPriorityFields := {old := oldWord,full := fullWord,source := key,ranks,reach}
  have oldFrame := preparedPriorityFrame false oldWord fullWord key ranks reach
  have oldSearch := preparedPrioritySearch false graph old source target
  have first := preparedPriorityThen oldFrame oldSearch
  have oldFits : oldWord.length+ranks.length+key.length≤size := by dsimp only [size]; omega
  have fullFits : fullWord.length+ranks.length+key.length≤size := by dsimp only [size]; omega
  have prepFits : ranks.length+reach.length≤size := by dsimp only [size]; omega
  have oldClock := preparedPriorityClockMono oldFits
  have fullClock := preparedPriorityClockMono fullFits
  have answerShape : answer = (steinerUnaryPrioritySuccessor graph.toFinset old.toFinset eligible source).map Fin.val := by
    rw [steinerUnaryPrioritySuccessor_eq]
  change PreparedPriorityRun (steinerUnaryPreparedPriorityStart oldWord fullWord key ranks reach)
    (preparedPriorityCfg (some .inspect)
      {base with selected := (encodeSteinerUnaryFirstAlignedFlagRank
        ((steinerUnaryLeastSuccessor old.toFinset eligible source).map Fin.val))})
    (3*ranks.length+3*reach.length+6+steinerUnaryPreparedSuccessorClock.eval (oldWord.length+ranks.length+key.length)) at first
  cases oldChoice : steinerUnaryLeastSuccessor old.toFinset eligible source with
  | none =>
    rw [oldChoice] at first
    let result := encodeSteinerUnaryFirstAlignedFlagRank
      ((steinerUnaryLeastSuccessor graph.toFinset eligible source).map Fin.val)
    have back := preparedPriorityCheckMissing base
    have fullFrame := preparedPriorityFrame true oldWord fullWord key ranks reach
    have fullSearch := preparedPrioritySearch true graph old source target
    have stop : PreparedPriorityRun (preparedPriorityCfg (some .finish) {base with selected := result})
        (steinerUnaryPreparedPriorityHalted oldWord fullWord key ranks reach result) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
    have rest := preparedPriorityThen (preparedPriorityThen fullFrame fullSearch) stop
    have all := preparedPriorityThen (preparedPriorityThen first back) rest
    have chosen : encodeSteinerUnaryFirstAlignedFlagRank answer = result := by
      simp only [answerShape,steinerUnaryPrioritySuccessor,oldChoice,Option.none_or,result]
    rw [chosen]
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    change (3*ranks.length+3*reach.length+6+steinerUnaryPreparedSuccessorClock.eval (oldWord.length+ranks.length+key.length)+1)+
      (3*ranks.length+3*reach.length+6+steinerUnaryPreparedSuccessorClock.eval (fullWord.length+ranks.length+key.length)+1) ≤ _
    simp only [steinerUnaryPreparedPriorityClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  | some chosen =>
    rw [oldChoice] at first
    have keep := preparedPriorityKeep base chosen.val
    have all := preparedPriorityThen first keep
    have chosenCode : encodeSteinerUnaryFirstAlignedFlagRank answer = encodeSteinerUnaryFirstAlignedFlagRank (some chosen.val) := by
      simp only [answerShape,steinerUnaryPrioritySuccessor,oldChoice,Option.some_or,Option.map_some]
    rw [chosenCode]
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    change 3*ranks.length+3*reach.length+6+steinerUnaryPreparedSuccessorClock.eval (oldWord.length+ranks.length+key.length)+1 ≤ _
    simp only [steinerUnaryPreparedPriorityClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

end OnlineReachabilityPreservers
