import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinCandidateMachine
import OnlineReachabilityPreservers.SteinerLateThinReplay

/-! Update the ordered thin history with the actual non-diagonal no-hit reply. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinInsertArc (n : ℕ) := Fin n × Fin n
private abbrev ThinInsertSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinInsertWord := List ThinInsertSymbol
private abbrev ThinInsertRoute (height : ℕ) := steinerUnaryOriginalLateThinCandidateMachine height
private abbrev ThinInsertRows := steinerUnarySccAdjacencyRowsMachine
private abbrev ThinInsertPorts := Fin (66+(11+1))
private abbrev ThinInsertTapes := ThinInsertPorts → ThinInsertWord
private abbrev ThinInsertLower := Fin 66 → ThinInsertWord
private abbrev ThinInsertMiddle := Fin 11 → ThinInsertWord

private instance : Fintype ThinInsertSymbol := ThinInsertRows.Γk₀Fin
private instance : DecidableEq ThinInsertSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype (ThinInsertRoute 0).Λ := (ThinInsertRoute 0).ΛFin
private instance : Fintype (ThinInsertRoute 0).σ := (ThinInsertRoute 0).σFin
private instance : Fintype ThinInsertRows.Λ := ThinInsertRows.ΛFin
private instance : Fintype ThinInsertRows.σ := ThinInsertRows.σFin

private inductive ThinInsertLabel where
  | route (state : (ThinInsertRoute 0).Λ)
  | mark | collect | queue
  | insert (state : ThinInsertRows.Λ)
  | finish
  deriving Fintype

private abbrev ThinInsertRegister := Option ThinInsertSymbol × (ThinInsertRoute 0).σ × ThinInsertRows.σ
private abbrev ThinInsertCode := StackMachineTag.Program ThinInsertPorts ThinInsertSymbol ThinInsertLabel ThinInsertRegister
private def thinInsertInitial : ThinInsertRegister := (none,(ThinInsertRoute 0).initialState,ThinInsertRows.initialState)
private def thinInsertRecord (seen : Option ThinInsertSymbol) : ThinInsertRegister := (seen,thinInsertInitial.2)
private def thinInsertLow : Fin 66 ↪ ThinInsertPorts := Fin.castAddEmb (11+1)
private def thinInsertMid : Fin 11 ↪ ThinInsertPorts := (Fin.castAddEmb 1).trans (Fin.natAddEmb 66)
private def thinInsertScratch : ThinInsertPorts := 77
private def thinInsertDivider : ThinInsertSymbol := steinerGraphSeedEarlyDivider

private def thinInsertRouteTag : StackMachineTag ThinInsertSymbol ThinInsertSymbol
    (ThinInsertRoute 0).Λ ThinInsertLabel (ThinInsertRoute 0).σ ThinInsertRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ThinInsertRows.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinInsertRowsTag : StackMachineTag ThinInsertSymbol ThinInsertSymbol
    ThinInsertRows.Λ ThinInsertLabel ThinInsertRows.σ ThinInsertRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(ThinInsertRoute 0).initialState,r)
  readRegister := fun r => r.2.2
  writeLabel := .insert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinInsertCollect : StackPrefixMove ThinInsertPorts ThinInsertSymbol ThinInsertLabel ThinInsertRegister where
  source := thinInsertLow 64
  destination := thinInsertScratch
  apart := by decide
  delimiter := none
  insert := []
  again := .collect
  after := some .queue
  initial := thinInsertInitial
  record := thinInsertRecord
  read := Prod.fst
  read_record _ := rfl

private def thinInsertQueue : StackPrefixMove ThinInsertPorts ThinInsertSymbol ThinInsertLabel ThinInsertRegister where
  source := thinInsertScratch
  destination := thinInsertMid 8
  apart := by decide
  delimiter := none
  insert := []
  again := .queue
  after := some (.insert ThinInsertRows.main)
  initial := thinInsertInitial
  record := thinInsertRecord
  read := Prod.fst
  read_record _ := rfl

private def thinInsertProgram (height : ℕ) : ThinInsertLabel → ThinInsertCode
  | .route state => StackIndexEmbedding.statement thinInsertLow <|
      thinInsertRouteTag.returningStatement .mark ((ThinInsertRoute height).m state)
  | .mark => push (thinInsertMid 8) (fun _ => thinInsertDivider) (goto fun _ => .collect)
  | .collect => thinInsertCollect.code
  | .queue => thinInsertQueue.code
  | .insert state => StackIndexEmbedding.statement thinInsertMid <|
      thinInsertRowsTag.returningStatement .finish (ThinInsertRows.m state)
  | .finish => pop (thinInsertMid 8) (fun _ _ => thinInsertInitial) halt

/-- Insert the current thin candidate only when it is absent from the supplied history. -/
abbrev steinerUnaryOriginalLateThinInsertionMachine (height : ℕ) : FinTM2 where
  K := ThinInsertPorts
  k₀ := thinInsertLow (ThinInsertRoute height).k₀
  k₁ := thinInsertMid ThinInsertRows.k₁
  Γ _ := ThinInsertSymbol
  Λ := ThinInsertLabel
  σ := ThinInsertRegister
  main := .route (ThinInsertRoute height).main
  initialState := thinInsertInitial
  m := thinInsertProgram height

private abbrev ThinInsertHost := steinerUnaryOriginalLateThinInsertionMachine
private def thinInsertTapes (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch : ThinInsertWord) : ThinInsertTapes :=
  Fin.addCases lower (Fin.addCases middle (fun _ : Fin 1 => scratch))
private def thinInsertCfg (height : ℕ) (label : Option ThinInsertLabel) (lower : ThinInsertLower) (middle : ThinInsertMiddle)
    (scratch : ThinInsertWord := []) : (ThinInsertHost height).Cfg := ⟨label,thinInsertInitial,thinInsertTapes lower middle scratch⟩
private abbrev ThinInsertRun {height : ℕ} (first last : (ThinInsertHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThinInsertHost height).step first (some last) ticks

private def thinInsertSaved (seen queue : ThinInsertWord) : ThinInsertMiddle :=
  fun p => if p=7 then seen else if p=8 then queue else []

/-- Supply an original request frame and previously admitted rows in reverse chronological order. -/
def steinerUnaryOriginalLateThinInsertionStart (height : ℕ) (input seen : ThinInsertWord) : (ThinInsertHost height).Cfg :=
  thinInsertCfg height (some (ThinInsertHost height).main) (steinerUnaryOriginalLateThinCandidateStart height input).stk
    (thinInsertSaved seen [])

/-- Keep the original decision archives and the exact updated reversed history. -/
def steinerUnaryOriginalLateThinInsertionHalted (height : ℕ) (lower : ThinInsertLower) (seen : ThinInsertWord) : (ThinInsertHost height).Cfg :=
  thinInsertCfg height none lower (thinInsertSaved seen [])

/-- Insert at most the one actual no-hit candidate, without duplicating a previously admitted pair. -/
noncomputable def steinerUnaryOriginalLateThinInsertionRows {n : ℕ} (height : ℕ) (graph : List (ThinInsertArc n))
    (tape : List Bool) (demand : ThinInsertArc n) (seen : List (ThinInsertArc n)) : List (ThinInsertArc n) :=
  let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  (insertListWithChecks (steinerUnaryLateThinCandidateRows demand mode) seen).1

private def thinInsertThen {height : ℕ} {first middle last : (ThinInsertHost height).Cfg} {x y : ℕ}
    (before : ThinInsertRun first middle x) (after : ThinInsertRun middle last y) : ThinInsertRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinInsertAtLow (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch : ThinInsertWord) (i : Fin 66) :
    thinInsertTapes lower middle scratch (thinInsertLow i)=lower i := by
  simp [thinInsertTapes,thinInsertLow,Fin.castAddEmb_apply]
private theorem thinInsertAtMid (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch : ThinInsertWord) (i : Fin 11) :
    thinInsertTapes lower middle scratch (thinInsertMid i)=middle i := by
  change Fin.addCases (motive := fun _ => ThinInsertWord) lower
    (Fin.addCases (motive := fun _ => ThinInsertWord) middle (fun _ : Fin 1 => scratch)) (Fin.natAdd 66 (Fin.castAdd 1 i))=_
  rw [Fin.addCases_right,Fin.addCases_left]
private theorem thinInsertAtScratch (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch : ThinInsertWord) :
    thinInsertTapes lower middle scratch thinInsertScratch=scratch := by
  change Fin.addCases (motive := fun _ => ThinInsertWord) lower
    (Fin.addCases (motive := fun _ => ThinInsertWord) middle (fun _ : Fin 1 => scratch)) (Fin.natAdd 66 (Fin.natAdd 11 (0 : Fin 1)))=_
  rw [Fin.addCases_right,Fin.addCases_right]

private theorem thinInsertTapesExt (a b : ThinInsertTapes)
    (low : ∀ i, a (thinInsertLow i)=b (thinInsertLow i)) (mid : ∀ i, a (thinInsertMid i)=b (thinInsertMid i))
    (scratch : a thinInsertScratch=b thinInsertScratch) : a=b := by
  funext p
  refine Fin.addCases (motive := fun p => a p=b p) low ?_ p
  intro i
  refine Fin.addCases (motive := fun j => a (Fin.natAdd 66 j)=b (Fin.natAdd 66 j)) mid ?_ i
  intro j
  rw [show j=(0 : Fin 1) from Subsingleton.elim _ _]
  exact scratch

/-- The request frame and reversed history occupy separate input tapes. -/
theorem steinerUnaryOriginalLateThinInsertionStart_stk (height : ℕ) (input seen : ThinInsertWord) :
    (steinerUnaryOriginalLateThinInsertionStart height input seen).stk=fun p =>
      if p=56 then input else if p=73 then seen else [] := by
  change thinInsertTapes (fun i => if i=56 then input else []) (thinInsertSaved seen []) []=_
  apply thinInsertTapesExt
  · intro i
    have frame : thinInsertLow i=56 ↔ i=56 := by
      change thinInsertLow i=thinInsertLow 56 ↔ i=56
      exact thinInsertLow.injective.eq_iff
    have prior : thinInsertLow i≠73 := by
      intro same
      have values : i.val=73 := congrArg Fin.val same
      omega
    simp only [thinInsertAtLow,frame,prior,ite_false]
  · intro i
    have frame : thinInsertMid i≠56 := by
      intro same
      have values : 66+i.val=56 := congrArg Fin.val same
      omega
    have prior : thinInsertMid i=73 ↔ i=7 := by
      change thinInsertMid i=thinInsertMid 7 ↔ i=7
      exact thinInsertMid.injective.eq_iff
    simp only [thinInsertAtMid,thinInsertSaved,frame,prior,ite_false,ite_self]
  · rw [thinInsertAtScratch]
    rfl

/-- Only the original-decision bank needs erasing before the next request. -/
theorem steinerUnaryOriginalLateThinInsertionHalted_stk (height : ℕ) (lower : ThinInsertLower) (history : ThinInsertWord) :
    (steinerUnaryOriginalLateThinInsertionHalted height lower history).stk=
      Fin.addCases (motive:=fun _ => ThinInsertWord) lower (fun p : Fin (11+1) => if p=7 then history else []) := by
  change thinInsertTapes lower (thinInsertSaved history []) []=_
  apply thinInsertTapesExt
  · intro i
    rw [thinInsertAtLow]
    change lower i=Fin.addCases (motive:=fun _ => ThinInsertWord) lower (fun p : Fin (11+1) => if p=7 then history else []) (Fin.castAdd _ i)
    rw [Fin.addCases_left]
  · intro i
    rw [thinInsertAtMid]
    change thinInsertSaved history [] i = Fin.addCases (motive:=fun _ => ThinInsertWord) lower
      (fun p : Fin (11+1) => if p=7 then history else []) (Fin.natAdd 66 (Fin.castAdd 1 i))
    rw [Fin.addCases_right]
    have port : Fin.castAdd 1 i=7 ↔ i=7 := by
      change (Fin.castAddEmb 1) i=(Fin.castAddEmb 1) 7 ↔ i=7
      exact (Fin.castAddEmb 1).injective.eq_iff
    simp only [thinInsertSaved,port,ite_self]
  · rw [thinInsertAtScratch]
    rfl

private theorem thinInsertLowMid (i : Fin 66) (j : Fin 11) : thinInsertLow i≠thinInsertMid j := by
  intro same
  have values : i.val=66+j.val := congrArg Fin.val same
  omega
private theorem thinInsertLowScratch (i : Fin 66) : thinInsertLow i≠thinInsertScratch := by
  intro same
  have values : i.val=77 := congrArg Fin.val same
  omega
private theorem thinInsertMidScratch (i : Fin 11) : thinInsertMid i≠thinInsertScratch := by
  intro same
  have values : 66+i.val=77 := congrArg Fin.val same
  omega

private theorem thinInsertSetLow (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch word : ThinInsertWord) (slot : Fin 66) :
    Function.update (thinInsertTapes lower middle scratch) (thinInsertLow slot) word=
      thinInsertTapes (Function.update lower slot word) middle scratch := by
  apply thinInsertTapesExt
  · intro i
    by_cases same : i=slot
    · subst i
      simp only [Function.update_self,thinInsertAtLow]
    · have apart : thinInsertLow i≠thinInsertLow slot := fun h => same (thinInsertLow.injective h)
      simp only [Function.update_of_ne apart,thinInsertAtLow,Function.update_of_ne same]
  · intro i
    simp only [Function.update_of_ne (thinInsertLowMid slot i).symm,thinInsertAtMid]
  · simp only [Function.update_of_ne (thinInsertLowScratch slot).symm,thinInsertAtScratch]

private theorem thinInsertSetMid (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch word : ThinInsertWord) (slot : Fin 11) :
    Function.update (thinInsertTapes lower middle scratch) (thinInsertMid slot) word=
      thinInsertTapes lower (Function.update middle slot word) scratch := by
  apply thinInsertTapesExt
  · intro i
    simp only [Function.update_of_ne (thinInsertLowMid i slot),thinInsertAtLow]
  · intro i
    by_cases same : i=slot
    · subst i
      simp only [Function.update_self,thinInsertAtMid]
    · have apart : thinInsertMid i≠thinInsertMid slot := fun h => same (thinInsertMid.injective h)
      simp only [Function.update_of_ne apart,thinInsertAtMid,Function.update_of_ne same]
  · simp only [Function.update_of_ne (thinInsertMidScratch slot).symm,thinInsertAtScratch]

private theorem thinInsertSetScratch (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch word : ThinInsertWord) :
    Function.update (thinInsertTapes lower middle scratch) thinInsertScratch word=thinInsertTapes lower middle word := by
  apply thinInsertTapesExt
  · intro i
    simp only [Function.update_of_ne (thinInsertLowScratch i),thinInsertAtLow]
  · intro i
    simp only [Function.update_of_ne (thinInsertMidScratch i),thinInsertAtMid]
  · simp only [Function.update_self,thinInsertAtScratch]

private theorem thinInsertSetQueue (seen queue word : ThinInsertWord) :
    Function.update (thinInsertSaved seen queue) 8 word=thinInsertSaved seen word := by
  funext i
  by_cases onQueue : i=8
  · subst i
    rfl
  · simp [thinInsertSaved,onQueue]

private theorem thinInsertMountLow (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch : ThinInsertWord) :
    StackIndexEmbedding.tapesAt thinInsertLow (fun i => (lower i).map id) (thinInsertTapes (fun _ => []) middle scratch)=
      thinInsertTapes lower middle scratch := by
  apply thinInsertTapesExt
  · intro i
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,thinInsertAtLow]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => thinInsertLowMid j i),thinInsertAtMid,thinInsertAtMid]
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ thinInsertLowScratch,thinInsertAtScratch,thinInsertAtScratch]

private theorem thinInsertMountMid (lower : ThinInsertLower) (middle : ThinInsertMiddle) (scratch : ThinInsertWord) :
    StackIndexEmbedding.tapesAt thinInsertMid (fun i => (middle i).map id) (thinInsertTapes lower (fun _ => []) scratch)=
      thinInsertTapes lower middle scratch := by
  apply thinInsertTapesExt
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => (thinInsertLowMid i j).symm),thinInsertAtLow,thinInsertAtLow]
  · intro i
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,thinInsertAtMid]
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ thinInsertMidScratch,thinInsertAtScratch,thinInsertAtScratch]

private noncomputable def thinInsertRouteRun {height n : ℕ} (graph : List (ThinInsertArc n))
    (demand : ThinInsertArc n) (tape : List Bool) (seen suffix : ThinInsertWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape suffix
    let last := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix
    ThinInsertRun (steinerUnaryOriginalLateThinInsertionStart height input seen)
      (thinInsertCfg height (some .mark) last.stk (thinInsertSaved seen []))
      ((steinerUnaryOriginalLateThinCandidateClock height).eval (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length) := by
  intro input last
  let first := steinerUnaryOriginalLateThinCandidateStart height input
  let extra := thinInsertTapes (fun _ => []) (thinInsertSaved seen []) []
  let mount := StackIndexEmbedding.mountedReturn thinInsertLow thinInsertRouteTag .mark extra
  have child := StackIndexEmbedding.mountedReturn_run thinInsertLow thinInsertRouteTag .mark extra
    (base:=(ThinInsertRoute height).m) (host:=thinInsertProgram height) (fun _ => rfl)
    (steinerUnaryOriginalLateThinCandidateMachine_run height graph demand tape suffix)
  have entered : mount first=steinerUnaryOriginalLateThinInsertionStart height input seen := by
    apply congrArg (fun t : ThinInsertTapes => (⟨some (ThinInsertHost height).main,thinInsertInitial,t⟩ : (ThinInsertHost height).Cfg))
    exact thinInsertMountLow first.stk _ _
  have returned : mount last=thinInsertCfg height (some .mark) last.stk (thinInsertSaved seen []) := by
    apply congrArg (fun t : ThinInsertTapes => (⟨some .mark,thinInsertInitial,t⟩ : (ThinInsertHost height).Cfg))
    exact thinInsertMountLow last.stk _ _
  change ThinInsertRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private def thinInsertFrameCandidate {height : ℕ} (lower : ThinInsertLower) (seen word : ThinInsertWord) (actual : lower 64=word) :
    ThinInsertRun (thinInsertCfg height (some .mark) lower (thinInsertSaved seen []))
      (thinInsertCfg height (some (.insert ThinInsertRows.main)) (Function.update lower 64 []) (thinInsertSaved seen (word++[thinInsertDivider])))
      (2*word.length+3) := by
  let marked := thinInsertSaved seen [thinInsertDivider]
  let cleared := Function.update lower 64 []
  have mark : ThinInsertRun (thinInsertCfg height (some .mark) lower (thinInsertSaved seen []))
      (thinInsertCfg height (some .collect) lower marked) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .collect,thinInsertInitial,Function.update (thinInsertTapes lower (thinInsertSaved seen []) [])
      (thinInsertMid 8) [thinInsertDivider]⟩ : (ThinInsertHost height).Cfg)=_
    rw [thinInsertSetMid,thinInsertSetQueue]
    rfl
  let before := thinInsertTapes lower marked []
  have live : before (thinInsertLow 64)=word := (thinInsertAtLow _ _ _ 64).trans actual
  have collect := thinInsertCollect.runAll (host:=thinInsertProgram height) rfl word before live rfl
  change ThinInsertRun (thinInsertCfg height (some .collect) lower marked)
    (⟨some .queue,thinInsertInitial,Function.update (Function.update before thinInsertScratch
      ([]++word.reverse++before thinInsertScratch)) (thinInsertLow 64) []⟩ : (ThinInsertHost height).Cfg) (word.length+1) at collect
  have firstEmpty : before thinInsertScratch=[] := thinInsertAtScratch _ _ _
  simp only [List.nil_append,firstEmpty,List.append_nil,before,thinInsertSetScratch,thinInsertSetLow] at collect
  let folded := thinInsertTapes cleared marked word.reverse
  have queue := thinInsertQueue.runAll (host:=thinInsertProgram height) rfl word.reverse folded (thinInsertAtScratch _ _ _) rfl
  change ThinInsertRun (thinInsertCfg height (some .queue) cleared marked word.reverse)
    (⟨some (.insert ThinInsertRows.main),thinInsertInitial,Function.update (Function.update folded (thinInsertMid 8)
      ([]++word.reverse.reverse++folded (thinInsertMid 8))) thinInsertScratch []⟩ : (ThinInsertHost height).Cfg) (word.reverse.length+1) at queue
  have delimiter : folded (thinInsertMid 8)=[thinInsertDivider] := thinInsertAtMid _ _ _ 8
  simp only [List.nil_append,delimiter,List.reverse_reverse,List.length_reverse,folded,thinInsertSetMid,thinInsertSetScratch,
    marked,thinInsertSetQueue] at queue
  have all := thinInsertThen (thinInsertThen mark collect) queue
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private noncomputable def thinInsertDedupRun {height n : ℕ} (lower : ThinInsertLower) (candidates seen : List (ThinInsertArc n)) :
    let word := encodeSteinerUnaryCutRowStream candidates
    let old := encodeSteinerUnaryCutRowStream seen
    let result := encodeSteinerUnaryCutRowStream (insertListWithChecks candidates seen).1
    ThinInsertRun (thinInsertCfg height (some (.insert ThinInsertRows.main)) lower (thinInsertSaved old (word++[thinInsertDivider])))
      (thinInsertCfg height (some .finish) lower (thinInsertSaved result [thinInsertDivider]))
      (steinerUnarySccAdjacencyRowsClock.eval (word.length+old.length)) := by
  intro word old result
  let first := steinerUnarySccAdjacencyRowsStartFrom (encodeSteinerUnarySccAdjacencyRows candidates []) old
  let last := steinerUnarySccAdjacencyRowsHalted [thinInsertDivider] result
  let extra := thinInsertTapes lower (fun _ => []) []
  let mount := StackIndexEmbedding.mountedReturn thinInsertMid thinInsertRowsTag .finish extra
  have run := StackIndexEmbedding.mountedReturn_run thinInsertMid thinInsertRowsTag .finish extra
    (base:=ThinInsertRows.m) (host:=thinInsertProgram height) (fun _ => rfl)
    (steinerUnarySccAdjacencyRowsMachine_run_from candidates seen [])
  have enters : mount first=thinInsertCfg height (some (.insert ThinInsertRows.main)) lower (thinInsertSaved old (word++[thinInsertDivider])) := by
    apply congrArg (fun t : ThinInsertTapes => (⟨some (.insert ThinInsertRows.main),thinInsertInitial,t⟩ : (ThinInsertHost height).Cfg))
    have chart : first.stk=thinInsertSaved old (word++[thinInsertDivider]) := by
      funext i
      fin_cases i <;> rfl
    exact (thinInsertMountMid lower first.stk []).trans (congrArg (fun middle : ThinInsertMiddle => thinInsertTapes lower middle []) chart)
  have returns : mount last=thinInsertCfg height (some .finish) lower (thinInsertSaved result [thinInsertDivider]) := by
    apply congrArg (fun t : ThinInsertTapes => (⟨some .finish,thinInsertInitial,t⟩ : (ThinInsertHost height).Cfg))
    have chart : last.stk=thinInsertSaved result [thinInsertDivider] := by
      funext i
      fin_cases i <;> rfl
    exact (thinInsertMountMid lower last.stk []).trans (congrArg (fun middle : ThinInsertMiddle => thinInsertTapes lower middle []) chart)
  change ThinInsertRun (mount first) (mount last) _ at run
  rw [enters,returns] at run
  exact run

private def thinInsertStop {height : ℕ} (lower : ThinInsertLower) (seen : ThinInsertWord) :
    ThinInsertRun (thinInsertCfg height (some .finish) lower (thinInsertSaved seen [thinInsertDivider]))
      (steinerUnaryOriginalLateThinInsertionHalted height lower seen) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let chart := thinInsertTapes lower (thinInsertSaved seen [thinInsertDivider]) []
  change some (⟨none,thinInsertInitial,Function.update chart (thinInsertMid 8) (chart (thinInsertMid 8)).tail⟩ : (ThinInsertHost height).Cfg)=_
  have endMark : chart (thinInsertMid 8)=[thinInsertDivider] := thinInsertAtMid _ _ _ 8
  rw [endMark]
  change some (⟨none,thinInsertInitial,Function.update (thinInsertTapes lower (thinInsertSaved seen [thinInsertDivider]) [])
    (thinInsertMid 8) []⟩ : (ThinInsertHost height).Cfg)=_
  rw [thinInsertSetMid,thinInsertSetQueue]
  rfl

private theorem thinInsertCandidateWidth {height n : ℕ} (graph : List (ThinInsertArc n)) (tape : List Bool) (demand : ThinInsertArc n) :
    (encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidateRows demand
      (steinerUnaryOriginalLateDecisionAnswer height graph demand tape))).length ≤ (steinerUnaryOriginalLateDemand demand).length := by
  simpa only [steinerUnaryLateThinCandidates,List.flatMap_cons,List.flatMap_nil,List.append_nil,steinerUnaryOriginalLateDemand_bare]
    using steinerUnaryLateThinCandidates_encoded_length_le height graph tape [demand]

/-- Inserting a thin candidate adds at most the bytes of the original request. -/
theorem steinerUnaryOriginalLateThinInsertionRows_length_le {n : ℕ} (height : ℕ) (graph : List (ThinInsertArc n))
    (tape : List Bool) (demand : ThinInsertArc n) (seen : List (ThinInsertArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen)).length ≤
      (encodeSteinerUnaryCutRowStream seen).length+(steinerUnaryOriginalLateDemand demand).length := by
  let candidate := steinerUnaryLateThinCandidateRows demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
  have cap := steinerUnarySccAdjacencyRowsFrom_length_le candidate seen
  have one : (encodeSteinerUnaryCutRowStream candidate).length ≤ (steinerUnaryOriginalLateDemand demand).length :=
    thinInsertCandidateWidth (height:=height) graph tape demand
  change (encodeSteinerUnaryCutRowStream (insertListWithChecks candidate seen).1).length ≤ _
  exact cap.trans (by omega)

/-- The native update retains the decision data and the exact new reversed thin history. -/
noncomputable def steinerUnaryOriginalLateThinInsertionFinal (height : ℕ) {n : ℕ} (graph : List (ThinInsertArc n))
    (tape : List Bool) (demand : ThinInsertArc n) (seen : List (ThinInsertArc n)) (suffix : ThinInsertWord) : (ThinInsertHost height).Cfg :=
  let decision := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix
  let rows := steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen
  steinerUnaryOriginalLateThinInsertionHalted height (Function.update decision.stk 64 []) (encodeSteinerUnaryCutRowStream rows)

/-- Read the updated thin history on tape 73. -/
theorem steinerUnaryOriginalLateThinInsertionFinal_rows (height : ℕ) {n : ℕ} (graph : List (ThinInsertArc n))
    (tape : List Bool) (demand : ThinInsertArc n) (seen : List (ThinInsertArc n)) (suffix : ThinInsertWord) :
    (steinerUnaryOriginalLateThinInsertionFinal height graph tape demand seen suffix).stk 73=
      encodeSteinerUnaryCutRowStream (steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen) := by
  let decision := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix
  let word := encodeSteinerUnaryCutRowStream (steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen)
  change thinInsertTapes (Function.update decision.stk 64 []) (thinInsertSaved word []) [] (thinInsertMid 7)=word
  rw [thinInsertAtMid]
  rfl

private theorem thinInsertPolynomialMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y grows
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grows _)

/-- Charge the finite-tape decision, candidate transfer, and native history scan. -/
noncomputable def steinerUnaryOriginalLateThinInsertionClock (height : ℕ) : Polynomial ℕ :=
  steinerUnaryOriginalLateThinCandidateClock height+steinerUnarySccAdjacencyRowsClock+Polynomial.C 2*Polynomial.X+Polynomial.C 4

/-- Compute one exact thin history update from the original graph, actual finite tape, and directed request. -/
noncomputable def steinerUnaryOriginalLateThinInsertionMachine_run (height : ℕ) {n : ℕ} (graph : List (ThinInsertArc n))
    (tape : List Bool) (demand : ThinInsertArc n) (seen : List (ThinInsertArc n)) (suffix : ThinInsertWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape suffix
    let history := encodeSteinerUnaryCutRowStream seen
    let size := (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length+history.length
    ThinInsertRun (steinerUnaryOriginalLateThinInsertionStart height input history)
      (steinerUnaryOriginalLateThinInsertionFinal height graph tape demand seen suffix)
      ((steinerUnaryOriginalLateThinInsertionClock height).eval size) := by
  intro input history size
  let decision := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix
  let frameSize := (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length
  let candidates := steinerUnaryLateThinCandidateRows demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
  let word := encodeSteinerUnaryCutRowStream candidates
  let ready := Function.update decision.stk 64 []
  let answer := encodeSteinerUnaryCutRowStream (insertListWithChecks candidates seen).1
  have classify := thinInsertRouteRun (height:=height) graph demand tape history suffix
  have selected : decision.stk 64=word := steinerUnaryOriginalLateThinCandidateFinal_row height graph demand tape suffix
  have queue := thinInsertFrameCandidate (height:=height) decision.stk history word selected
  have dedup := thinInsertDedupRun (height:=height) ready candidates seen
  have stop := thinInsertStop (height:=height) ready answer
  have run := thinInsertThen (thinInsertThen (thinInsertThen classify queue) dedup) stop
  have wordFits : word.length≤(steinerUnaryOriginalLateDemand demand).length := thinInsertCandidateWidth (height:=height) graph tape demand
  have requestFits : (steinerUnaryOriginalLateDemand demand).length≤frameSize := by
    simp only [frameSize,encodeSteinerUnaryOriginalLateDecision,List.length_append,List.length_cons,List.length_nil]
    omega
  have sizeShape : size=frameSize+history.length := rfl
  have clockRoute : (steinerUnaryOriginalLateThinCandidateClock height).eval frameSize≤
      (steinerUnaryOriginalLateThinCandidateClock height).eval size := thinInsertPolynomialMono _ (by omega)
  have clockDedup : steinerUnarySccAdjacencyRowsClock.eval (word.length+history.length)≤steinerUnarySccAdjacencyRowsClock.eval size :=
    thinInsertPolynomialMono _ (by omega)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryOriginalLateThinCandidateClock height).eval frameSize+(2*word.length+3)+
    steinerUnarySccAdjacencyRowsClock.eval (word.length+history.length)+1≤_
  simp only [steinerUnaryOriginalLateThinInsertionClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
