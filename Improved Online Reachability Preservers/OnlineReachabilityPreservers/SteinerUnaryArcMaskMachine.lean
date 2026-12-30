import OnlineReachabilityPreservers.SteinerNativeSeedIndexOrders
import OnlineReachabilityPreservers.SteinerUnaryGraphArcFlagsMachine

/-! Filter unary arc rows by a consecutive list of membership flags. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

abbrev SteinerArcMaskSymbol := Bool ⊕ Option Bool

private inductive ArcMaskLabel where
  | flags | restoreFlags | choose | first | second | finish
  deriving DecidableEq

private instance : Fintype ArcMaskLabel where
  elems := {.flags,.restoreFlags,.choose,.first,.second,.finish}
  complete := by intro label; cases label <;> simp

private abbrev ArcMaskRegister := Option SteinerArcMaskSymbol × Bool
private abbrev ArcMaskCode := StackMachineTag.Program (Fin 4) SteinerArcMaskSymbol ArcMaskLabel ArcMaskRegister

private def arcMaskDivider : SteinerArcMaskSymbol := Sum.inr (some false)
private def arcMaskEndpointEnd : SteinerArcMaskSymbol := Sum.inr none
private def arcMaskTally : SteinerArcMaskSymbol := Sum.inr (some true)
private def arcMaskInitial : ArcMaskRegister := (none,false)

private def arcMaskNext (label : ArcMaskLabel) : ArcMaskCode :=
  load (fun r => (none,r.2)) (goto fun _ => label)
private def arcMaskStop : ArcMaskCode := load (fun _ => arcMaskInitial) halt
private def arcMaskPop (slot : Fin 4) (rest : ArcMaskCode) : ArcMaskCode :=
  pop slot (fun r word => (word,r.2)) rest
private def arcMaskKeep (slot : Fin 4) (rest : ArcMaskCode) : ArcMaskCode :=
  push slot (fun r => r.1.getD arcMaskDivider) rest
private def arcMaskMove (src dst : Fin 4) (again : ArcMaskLabel) (finish : ArcMaskCode) : ArcMaskCode :=
  arcMaskPop src <| branch (fun r => r.1.isSome) (arcMaskKeep dst (arcMaskNext again)) finish
private def arcMaskFlagValue : Option SteinerArcMaskSymbol → Bool
  | some (Sum.inl value) => value
  | _ => false
private def arcMaskIsFlag : Option SteinerArcMaskSymbol → Bool
  | some (Sum.inl _) => true
  | _ => false
private def arcMaskEndpoint (again next : ArcMaskLabel) : ArcMaskCode :=
  let progress := branch (fun r => r.1 == some arcMaskEndpointEnd) (arcMaskNext next) (arcMaskNext again)
  arcMaskPop 0 (branch Prod.snd (arcMaskKeep 3 progress) progress)

private def arcMaskProgram : ArcMaskLabel → ArcMaskCode
  | .flags => arcMaskPop 0 <| branch (fun r => arcMaskIsFlag r.1)
      (arcMaskKeep 1 (arcMaskNext .flags)) (arcMaskNext .restoreFlags)
  | .restoreFlags => arcMaskMove 1 2 .restoreFlags (arcMaskNext .choose)
  | .choose => arcMaskPop 2 <| branch (fun r => r.1.isSome)
      (load (fun r => (none,arcMaskFlagValue r.1)) (goto fun _ => .first))
      (arcMaskNext .finish)
  | .first => arcMaskEndpoint .first .second
  | .second => arcMaskEndpoint .second .choose
  | .finish => arcMaskMove 3 0 .finish arcMaskStop

/-- Select one membership flag per unary arc row and output the
selected rows in their original order. -/
abbrev steinerUnaryArcMaskMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := SteinerArcMaskSymbol
  Λ := ArcMaskLabel
  main := .flags
  σ := ArcMaskRegister
  initialState := arcMaskInitial
  m := arcMaskProgram

abbrev SteinerArcMaskRequest := List (Bool × (ℕ × ℕ))

/-- Supply the flags in order before the two unary endpoint fields of every row. -/
def encodeSteinerUnaryArcMask (rows : SteinerArcMaskRequest) : List SteinerArcMaskSymbol :=
  (rows.map fun row => Sum.inl row.1)++arcMaskDivider::(encodeSteinerUnaryArcRows (rows.map Prod.snd)).map Sum.inr

/-- The exact subsequence indicated by the membership flags. -/
def steinerUnaryArcMaskAnswer (rows : SteinerArcMaskRequest) : List SteinerArcMaskSymbol :=
  (encodeSteinerUnaryArcRows (rows.filterMap fun (keep,row) => if keep then some row else none)).map Sum.inr

private def arcMaskTapes (live reverse flags archive : List SteinerArcMaskSymbol) : Fin 4 → List SteinerArcMaskSymbol :=
  ![live,reverse,flags,archive]

private def arcMaskCfg (label : Option ArcMaskLabel) (keep : Bool)
    (live reverse flags archive : List SteinerArcMaskSymbol) : steinerUnaryArcMaskMachine.Cfg :=
  ⟨label,(none,keep),arcMaskTapes live reverse flags archive⟩

private abbrev ArcMaskRun (a b : steinerUnaryArcMaskMachine.Cfg) (steps : ℕ) :=
  EvalsToInTime steinerUnaryArcMaskMachine.step a (some b) steps

private def arcMaskOne {a b : steinerUnaryArcMaskMachine.Cfg}
    (step : steinerUnaryArcMaskMachine.step a = some b) : ArcMaskRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def arcMaskThen {a b c : steinerUnaryArcMaskMachine.Cfg} {x y : ℕ}
    (first : ArcMaskRun a b x) (second : ArcMaskRun b c y) : ArcMaskRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem arcMaskUpdate0 (live reverse flags archive new : List SteinerArcMaskSymbol) :
    Function.update (arcMaskTapes live reverse flags archive) 0 new =
      arcMaskTapes new reverse flags archive := by
  funext i
  fin_cases i <;> rfl

private theorem arcMaskUpdate1 (live reverse flags archive new : List SteinerArcMaskSymbol) :
    Function.update (arcMaskTapes live reverse flags archive) 1 new =
      arcMaskTapes live new flags archive := by
  funext i
  fin_cases i <;> rfl

private theorem arcMaskUpdate2 (live reverse flags archive new : List SteinerArcMaskSymbol) :
    Function.update (arcMaskTapes live reverse flags archive) 2 new =
      arcMaskTapes live reverse new archive := by
  funext i
  fin_cases i <;> rfl

private theorem arcMaskUpdate3 (live reverse flags archive new : List SteinerArcMaskSymbol) :
    Function.update (arcMaskTapes live reverse flags archive) 3 new =
      arcMaskTapes live reverse flags new := by
  funext i
  fin_cases i <;> rfl

private theorem arcMaskReadFlag (flag : Bool) (rest reverse : List SteinerArcMaskSymbol) :
    steinerUnaryArcMaskMachine.step (arcMaskCfg (some .flags) false (Sum.inl flag::rest) reverse [] []) =
      some (arcMaskCfg (some .flags) false rest (Sum.inl flag::reverse) [] []) := by
  simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
    arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskUpdate0,arcMaskUpdate1]
  rfl

private theorem arcMaskReadDivider (rows reverse : List SteinerArcMaskSymbol) :
    steinerUnaryArcMaskMachine.step (arcMaskCfg (some .flags) false (arcMaskDivider::rows) reverse [] []) =
      some (arcMaskCfg (some .restoreFlags) false rows reverse [] []) := by
  simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
    arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskUpdate0]
  rfl

private def arcMaskReadFlags (flags : List Bool) (rows reverse : List SteinerArcMaskSymbol) :
    ArcMaskRun (arcMaskCfg (some .flags) false (flags.map Sum.inl++arcMaskDivider::rows) reverse [] [])
      (arcMaskCfg (some .restoreFlags) false rows ((flags.map Sum.inl).reverse++reverse) [] []) (flags.length+1) := by
  induction flags generalizing reverse with
  | nil => exact arcMaskOne (arcMaskReadDivider rows reverse)
  | cons flag flags ih =>
    have first := arcMaskOne (arcMaskReadFlag flag (flags.map Sum.inl++arcMaskDivider::rows) reverse)
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using arcMaskThen first (ih (Sum.inl flag::reverse))

private def arcMaskCopyProof
    (entry : List SteinerArcMaskSymbol → List SteinerArcMaskSymbol → steinerUnaryArcMaskMachine.Cfg)
    (exit : List SteinerArcMaskSymbol → steinerUnaryArcMaskMachine.Cfg)
    (step : ∀ s src dst, steinerUnaryArcMaskMachine.step (entry (s::src) dst) = some (entry src (s::dst)))
    (last : ∀ dst, steinerUnaryArcMaskMachine.step (entry [] dst) = some (exit dst))
    (src dst : List SteinerArcMaskSymbol) :
    ArcMaskRun (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact arcMaskOne (last dst)
  | cons s src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      arcMaskThen (arcMaskOne (step s src dst)) (ih (s::dst))

private def arcMaskRestoreFlags (rows reverse flags : List SteinerArcMaskSymbol) :
    ArcMaskRun (arcMaskCfg (some .restoreFlags) false rows reverse flags [])
      (arcMaskCfg (some .choose) false rows [] (reverse.reverse++flags) []) (reverse.length+1) := by
  refine arcMaskCopyProof (fun src dst => arcMaskCfg (some .restoreFlags) false rows src dst [])
    (fun dst => arcMaskCfg (some .choose) false rows [] dst []) ?_ ?_ reverse flags
  · intro s src dst
    simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
      arcMaskMove,arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskUpdate1,arcMaskUpdate2]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
      arcMaskMove,arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskUpdate1]
    rfl

private def arcMaskRestoreOutput (old : Bool) (rows archive : List SteinerArcMaskSymbol) :
    ArcMaskRun (arcMaskCfg (some .finish) old rows [] [] archive)
      (arcMaskCfg none false (archive.reverse++rows) [] [] []) (archive.length+1) := by
  refine arcMaskCopyProof (fun src dst => arcMaskCfg (some .finish) old dst [] [] src)
    (fun dst => arcMaskCfg none false dst [] [] []) ?_ ?_ archive rows
  · intro s src dst
    simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
      arcMaskMove,arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskUpdate3,arcMaskUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
      arcMaskMove,arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskStop,arcMaskUpdate3]
    rfl

private theorem arcMaskChoose (old keep : Bool) (rows flags archive : List SteinerArcMaskSymbol) :
    steinerUnaryArcMaskMachine.step (arcMaskCfg (some .choose) old rows [] (Sum.inl keep::flags) archive) =
      some (arcMaskCfg (some .first) keep rows [] flags archive) := by
  simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
    arcMaskPop,arcMaskNext,arcMaskUpdate2]
  rfl

private theorem arcMaskChooseEnd (old : Bool) (archive : List SteinerArcMaskSymbol) :
    steinerUnaryArcMaskMachine.step (arcMaskCfg (some .choose) old [] [] [] archive) =
      some (arcMaskCfg (some .finish) old [] [] [] archive) := by
  simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,
    arcMaskPop,arcMaskNext,arcMaskUpdate2]
  rfl

private def arcMaskField : Bool → ArcMaskLabel
  | false => .first
  | true => .second
private def arcMaskAfterField : Bool → ArcMaskLabel
  | false => .second
  | true => .choose

private theorem arcMaskReadTally (second keep : Bool) (rows flags archive : List SteinerArcMaskSymbol) :
    steinerUnaryArcMaskMachine.step (arcMaskCfg (some (arcMaskField second)) keep (arcMaskTally::rows) [] flags archive) =
      some (arcMaskCfg (some (arcMaskField second)) keep rows [] flags (if keep then arcMaskTally::archive else archive)) := by
  cases second <;> cases keep <;>
    simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,arcMaskField,
      arcMaskEndpoint,arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskUpdate0,arcMaskUpdate3] <;> rfl

private theorem arcMaskReadFieldEnd (second keep : Bool) (rows flags archive : List SteinerArcMaskSymbol) :
    steinerUnaryArcMaskMachine.step (arcMaskCfg (some (arcMaskField second)) keep (arcMaskEndpointEnd::rows) [] flags archive) =
      some (arcMaskCfg (some (arcMaskAfterField second)) keep rows [] flags
        (if keep then arcMaskEndpointEnd::archive else archive)) := by
  cases second <;> cases keep <;>
    simp only [FinTM2.step,steinerUnaryArcMaskMachine,arcMaskCfg,TM2.step,TM2.stepAux,arcMaskProgram,arcMaskField,
      arcMaskAfterField,arcMaskEndpoint,arcMaskPop,arcMaskKeep,arcMaskNext,arcMaskUpdate0,arcMaskUpdate3] <;> rfl

private def arcMaskReadEndpoint (second keep : Bool) (value : ℕ) (rows flags archive : List SteinerArcMaskSymbol) :
    ArcMaskRun
      (arcMaskCfg (some (arcMaskField second)) keep (List.replicate value arcMaskTally++arcMaskEndpointEnd::rows) [] flags archive)
      (arcMaskCfg (some (arcMaskAfterField second)) keep rows [] flags
        (if keep then arcMaskEndpointEnd::(List.replicate value arcMaskTally++archive) else archive)) (value+1) := by
  induction value generalizing archive with
  | zero => exact arcMaskOne (arcMaskReadFieldEnd second keep rows flags archive)
  | succ value ih =>
    have first := arcMaskOne (arcMaskReadTally second keep (List.replicate value arcMaskTally++arcMaskEndpointEnd::rows) flags archive)
    have together := arcMaskThen first (ih (if keep then arcMaskTally::archive else archive))
    have more : List.replicate value arcMaskTally++arcMaskTally::archive =
        List.replicate (value+1) arcMaskTally++archive := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    cases keep <;>
      simpa only [Bool.false_eq_true,eq_self_iff_true,ite_false,ite_true,more,List.replicate_succ,List.cons_append,Nat.add_comm] using together

private theorem arcMaskInit (input : List SteinerArcMaskSymbol) :
    initList steinerUnaryArcMaskMachine input = arcMaskCfg (some .flags) false input [] [] [] := by
  apply congrArg (fun stk : Fin 4 → List SteinerArcMaskSymbol =>
    (⟨some .flags,arcMaskInitial,stk⟩ : steinerUnaryArcMaskMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem arcMaskHalt (output : List SteinerArcMaskSymbol) :
    haltList steinerUnaryArcMaskMachine output = arcMaskCfg none false output [] [] [] := by
  apply congrArg (fun stk : Fin 4 → List SteinerArcMaskSymbol =>
    (⟨none,arcMaskInitial,stk⟩ : steinerUnaryArcMaskMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def arcMaskRows (rows : List (ℕ × ℕ)) : List SteinerArcMaskSymbol :=
  (encodeSteinerUnaryArcRows rows).map Sum.inr

private theorem arcMaskRowsCons (a b : ℕ) (rows : List (ℕ × ℕ)) :
    arcMaskRows ((a,b)::rows) =
      List.replicate a arcMaskTally++arcMaskEndpointEnd::(List.replicate b arcMaskTally++arcMaskEndpointEnd::arcMaskRows rows) := by
  simp only [arcMaskRows,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.map_cons,
    arcMaskTally,arcMaskEndpointEnd]

private theorem arcMaskRowsLengthCons (a b : ℕ) (rows : List (ℕ × ℕ)) :
    (arcMaskRows ((a,b)::rows)).length = a+b+2+(arcMaskRows rows).length := by
  rw [arcMaskRowsCons]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private def arcMaskKeepRows (rows : SteinerArcMaskRequest) (old : Bool) (archive : List SteinerArcMaskSymbol) :
    Σ keep : Bool,
      ArcMaskRun
        (arcMaskCfg (some .choose) old (arcMaskRows (rows.map Prod.snd)) [] (rows.map fun row => Sum.inl row.1) archive)
        (arcMaskCfg (some .finish) keep [] [] [] ((steinerUnaryArcMaskAnswer rows).reverse++archive))
        (rows.length+(arcMaskRows (rows.map Prod.snd)).length+1) := by
  induction rows generalizing old archive with
  | nil =>
    exact ⟨old,arcMaskOne (arcMaskChooseEnd old archive)⟩
  | cons row rows ih =>
    obtain ⟨keep, a,b⟩ := row
    let word := arcMaskRows (rows.map Prod.snd)
    let flagTail : List SteinerArcMaskSymbol := rows.map fun row => Sum.inl row.1
    let second := List.replicate b arcMaskTally++arcMaskEndpointEnd::word
    let firstOut := if keep then arcMaskEndpointEnd::(List.replicate a arcMaskTally++archive) else archive
    let secondOut := if keep then arcMaskEndpointEnd::(List.replicate b arcMaskTally++firstOut) else firstOut
    have root := arcMaskOne (arcMaskChoose old keep (List.replicate a arcMaskTally++arcMaskEndpointEnd::second) flagTail archive)
    have first := arcMaskReadEndpoint false keep a second flagTail archive
    have last := arcMaskReadEndpoint true keep b word flagTail firstOut
    obtain ⟨final,rest⟩ := ih keep secondOut
    have complete := arcMaskThen (arcMaskThen (arcMaskThen root first) last) rest
    have transformed : (steinerUnaryArcMaskAnswer ((keep,(a,b))::rows)).reverse++archive =
        (steinerUnaryArcMaskAnswer rows).reverse++secondOut := by
      change (arcMaskRows (((keep,(a,b))::rows).filterMap (fun (flag,edge) => if flag then some edge else none))).reverse++archive =
        (arcMaskRows (rows.filterMap (fun (flag,edge) => if flag then some edge else none))).reverse++secondOut
      cases keep
      · simp [secondOut,firstOut]
      · simp [secondOut,firstOut,arcMaskRowsCons,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc]
    simp only [List.map_cons]
    rw [arcMaskRowsCons,transformed]
    refine ⟨final,complete.toEvalsTo,complete.steps_le_m.trans ?_⟩
    change 1+(a+1)+(b+1)+(rows.length+word.length+1) ≤ _
    simp only [List.length_cons,List.length_append,List.length_replicate]
    change _ ≤ rows.length+1+(a+(b+(word.length+1)+1))+1
    omega

private theorem arcMaskOutputLength (rows : SteinerArcMaskRequest) :
    (steinerUnaryArcMaskAnswer rows).length ≤ (arcMaskRows (rows.map Prod.snd)).length := by
  change (arcMaskRows (rows.filterMap (fun (flag,edge) => if flag then some edge else none))).length ≤ _
  induction rows with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨flag,a,b⟩ := row
    let later := rows.filterMap (fun (flag,edge) => if flag then some edge else none)
    let word := arcMaskRows (rows.map Prod.snd)
    change (arcMaskRows later).length ≤ word.length at ih
    simp only [List.map_cons]
    rw [arcMaskRowsLengthCons]
    cases flag
    · change (arcMaskRows later).length ≤ a+b+2+word.length
      omega
    · change (arcMaskRows ((a,b)::later)).length ≤ a+b+2+word.length
      rw [arcMaskRowsLengthCons]
      omega

/-- The native selection reads each row and flag once after framing and
restores only the rows that survive. The transition bound is linear. -/
noncomputable def steinerUnaryArcMaskMachine_run (rows : SteinerArcMaskRequest) :
    let input := encodeSteinerUnaryArcMask rows
    TM2OutputsInTime steinerUnaryArcMaskMachine input (some (steinerUnaryArcMaskAnswer rows)) (3*input.length+1) := by
  let word := arcMaskRows (rows.map Prod.snd)
  let flags := rows.map Prod.fst
  let output := steinerUnaryArcMaskAnswer rows
  have read := arcMaskReadFlags flags word []
  rw [List.append_nil] at read
  have load := arcMaskRestoreFlags word (flags.map Sum.inl).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at load
  have flagFrame : flags.map (Sum.inl : Bool → SteinerArcMaskSymbol) = rows.map (fun row => Sum.inl row.1) := by
    simp only [flags,List.map_map,Function.comp_def]
  obtain ⟨keep,selected⟩ := arcMaskKeepRows rows false []
  rw [List.append_nil,← flagFrame] at selected
  have restore := arcMaskRestoreOutput keep [] output.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at restore
  have run := arcMaskThen (arcMaskThen (arcMaskThen read load) selected) restore
  change EvalsToInTime steinerUnaryArcMaskMachine.step (initList steinerUnaryArcMaskMachine _)
    (some (haltList steinerUnaryArcMaskMachine _)) _
  have inputShape : encodeSteinerUnaryArcMask rows = flags.map Sum.inl++arcMaskDivider::word := by
    rw [flagFrame]
    rfl
  rw [arcMaskInit,arcMaskHalt,inputShape]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have len := arcMaskOutputLength rows
  simp only [flags,List.length_append,List.length_cons,List.length_map]
  change rows.length+1+(rows.length+1)+(rows.length+word.length+1)+(output.length+1) ≤
    3*(rows.length+(word.length+1))+1
  change output.length ≤ word.length at len
  omega

/-- The complete all-pairs frame carries the actual membership flags. -/
def steinerUnaryArcMaskForGraph {n : ℕ} (G : Arcs (Fin n)) : SteinerArcMaskRequest :=
  (steinerAllArcQueries n).map (fun edge => (decide (edge ∈ G),steinerUnaryArcValues edge))

/-- From supplied graph membership flags and ordered candidate rows,
the machine returns the canonical graph arc rows. -/
noncomputable def steinerUnaryArcMaskMachine_canonical {n : ℕ} (G : Arcs (Fin n)) :
    let rows := steinerUnaryArcMaskForGraph G
    let input := encodeSteinerUnaryArcMask rows
    TM2OutputsInTime steinerUnaryArcMaskMachine input
      (some (arcMaskRows ((steinerPresentArcQueries G).map steinerUnaryArcValues))) (3*input.length+1) := by
  let rows := steinerUnaryArcMaskForGraph G
  let tagged := (steinerAllArcQueries n).map (fun edge => (decide (edge ∈ G),edge))
  have keep : rows.filterMap (fun (keep,row) => if keep then some row else none) =
      (steinerPresentArcQueries G).map steinerUnaryArcValues := by
    rw [← steinerPresentArcQueries_flags G]
    change List.filterMap (fun (keep,row) => if keep then some row else none) (steinerUnaryArcMaskForGraph G) =
      (tagged.filterMap (fun (keep,edge) => if keep then some edge else none)).map steinerUnaryArcValues
    have marked : steinerUnaryArcMaskForGraph G = tagged.map (fun (keep,edge) => (keep,steinerUnaryArcValues edge)) := by
      simp [steinerUnaryArcMaskForGraph,tagged,Function.comp_def]
    rw [marked,List.filterMap_map,List.map_filterMap]
    apply congrArg (fun f => tagged.filterMap f)
    funext row
    rcases row with ⟨flag,edge⟩
    cases flag <;> rfl
  have run := steinerUnaryArcMaskMachine_run rows
  change TM2OutputsInTime steinerUnaryArcMaskMachine (encodeSteinerUnaryArcMask rows)
    (some (arcMaskRows (rows.filterMap (fun (keep,row) => if keep then some row else none)))) _ at run
  rw [keep] at run
  exact run

/-- The graph-derived request consists of the exact membership stream
followed by the previously verified unary enumeration. -/
theorem encodeSteinerUnaryArcMask_graphFrame {n : ℕ} (G : Arcs (Fin n)) :
    encodeSteinerUnaryArcMask (steinerUnaryArcMaskForGraph G) =
      ((steinerAllArcQueries n).map fun e => Sum.inl (decide (e ∈ G)))++
        Sum.inr (some false)::(steinerUnaryArcEnumerationAnswer n).map Sum.inr := by
  simp only [encodeSteinerUnaryArcMask,steinerUnaryArcMaskForGraph,List.map_map,Function.comp_def,
    steinerUnaryArcEnumerationAnswer,arcMaskDivider]

theorem encodeSteinerUnaryArcMask_graphLength {n : ℕ} (G : Arcs (Fin n)) :
    (encodeSteinerUnaryArcMask (steinerUnaryArcMaskForGraph G)).length = n^3+2*n^2+1 := by
  rw [encodeSteinerUnaryArcMask_graphFrame]
  simp only [List.length_append,List.length_map,List.length_cons,steinerAllArcQueries_length,
    steinerUnaryArcEnumerationAnswer_length,pow_two]
  omega

/-- The prepared arc row selection is linear in the complete framed input length. -/
noncomputable def steinerUnaryArcMaskMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryArcMask id steinerUnaryArcMaskAnswer where
  tm := steinerUnaryArcMaskMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+Polynomial.C 1
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryArcMaskMachine_run input

end OnlineReachabilityPreservers
