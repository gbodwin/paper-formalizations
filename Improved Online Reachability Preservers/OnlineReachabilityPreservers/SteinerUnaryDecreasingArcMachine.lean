import OnlineReachabilityPreservers.SteinerHopColumnPaths
import OnlineReachabilityPreservers.SteinerUnaryArcSeedPairMachine

/-! Select the first outgoing arc at a given remaining hop count from
unary rows that already carry their destinations' exact hop values. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ArcPickSymbol := SteinerGraphSeedStartSymbol

private inductive ArcPickKey where
  | source | distance
  deriving DecidableEq

private instance : Fintype ArcPickKey where
  elems := {.source,.distance}
  complete := by intro key; cases key <;> simp

private inductive ArcPickLabel where
  | loadKey (key : ArcPickKey)
  | choose | compare (key : ArcPickKey) | restore (key : ArcPickKey)
  | payload | rejections | discard | drain | clear (key : ArcPickKey)
  deriving Fintype

private abbrev ArcPickRegister := Option ArcPickSymbol × Bool
private abbrev ArcPickCode := StackMachineTag.Program (Fin 5) ArcPickSymbol ArcPickLabel ArcPickRegister

private def arcPickTally : ArcPickSymbol := steinerGraphSeedWordSymbol (some true)
private def arcPickFieldEnd : ArcPickSymbol := steinerGraphSeedWordSymbol none
private def arcPickRowEnd : ArcPickSymbol := Sum.inr (Sum.inr (Sum.inl false))
private abbrev arcPickTallies (n : ℕ) := List.replicate n arcPickTally

private def arcPickSlot : ArcPickKey → Fin 5
  | .source => 1
  | .distance => 2

private def arcPickNext (label : ArcPickLabel) : ArcPickCode :=
  load (fun r => (none,r.2)) (goto fun _ => label)
private def arcPickStart (label : ArcPickLabel) : ArcPickCode :=
  load (fun _ => (none,true)) (goto fun _ => label)
private def arcPickStop : ArcPickCode := load (fun _ => (none,true)) halt
private def arcPickPop (slot : Fin 5) (rest : ArcPickCode) : ArcPickCode :=
  pop slot (fun r symbol => (symbol,r.2)) rest
private def arcPickPush (slot : Fin 5) (symbol : ArcPickSymbol) (rest : ArcPickCode) : ArcPickCode :=
  push slot (fun _ => symbol) rest
private def arcPickPeek (slot : Fin 5) (rest : ArcPickCode) : ArcPickCode :=
  peek slot (fun r symbol => (symbol,r.2)) rest
private def arcPickHasTally (r : ArcPickRegister) : Bool := decide (r.1 = some arcPickTally)

private def arcPickAfterLoad : ArcPickKey → ArcPickLabel
  | .source => .loadKey .distance
  | .distance => .choose

private def arcPickAfterRestore : ArcPickKey → ArcPickCode
  | .source => arcPickPush 4 arcPickFieldEnd (arcPickNext .payload)
  | .distance => arcPickNext .rejections

private def arcPickAfterClear : ArcPickKey → ArcPickCode
  | .source => arcPickNext (.clear .distance)
  | .distance => arcPickStop

private def arcPickProgram : ArcPickLabel → ArcPickCode
  | .loadKey key => arcPickPop 0 <| branch arcPickHasTally
      (arcPickPush (arcPickSlot key) arcPickTally (arcPickNext (.loadKey key)))
      (arcPickNext (arcPickAfterLoad key))
  | .choose => arcPickPeek 0 <|
      branch (fun r => r.1.isSome && decide (r.1 ≠ some (steinerSeedIndexFieldEnd true)))
        (arcPickStart (.compare .source)) (arcPickStart .drain)
  | .compare key => arcPickPop 0 <| branch arcPickHasTally
      (arcPickPop (arcPickSlot key) <| branch (fun r => r.1.isSome)
        (arcPickPush 3 arcPickTally (arcPickNext (.compare key)))
        (load (fun _ => (none,false)) (goto fun _ => .compare key)))
      (arcPickPeek (arcPickSlot key) <| load (fun r => (none,r.2 && r.1.isNone))
        (goto fun _ => .restore key))
  | .restore key => arcPickPop 3 <| branch (fun r => r.1.isSome)
      (arcPickPush (arcPickSlot key) arcPickTally (arcPickNext (.restore key)))
      (arcPickAfterRestore key)
  | .payload => arcPickPop 0 <| branch arcPickHasTally
      (arcPickPush 4 arcPickTally (arcPickNext .payload)) (arcPickNext (.compare .distance))
  | .rejections => arcPickPop 0 <|
      branch (fun r => decide (r.1 = some arcPickRowEnd))
        (branch Prod.snd (arcPickStart .drain) (arcPickStart .discard))
        (arcPickNext .rejections)
  | .discard => arcPickPop 4 <| branch (fun r => r.1.isSome)
      (arcPickNext .discard) (arcPickNext .choose)
  | .drain => arcPickPop 0 <| branch (fun r => r.1.isSome)
      (arcPickNext .drain) (arcPickNext (.clear .source))
  | .clear key => arcPickPop (arcPickSlot key) <| branch (fun r => r.1.isSome)
      (arcPickNext (.clear key)) (arcPickAfterClear key)

/-- The comparison restores both unary query counters before moving to
the next row. The first matching row supplies its exact destination field. -/
abbrev steinerUnaryDecreasingArcMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := ArcPickSymbol
  Λ := ArcPickLabel
  main := .loadKey .source
  σ := ArcPickRegister
  initialState := (none,true)
  m := arcPickProgram

private def arcPickTapes (word : List ArcPickSymbol) (source distance used : ℕ) (out : List ArcPickSymbol) :
    Fin 5 → List ArcPickSymbol :=
  ![word,arcPickTallies source,arcPickTallies distance,arcPickTallies used,out]

private def arcPickCfg (label : Option ArcPickLabel) (word : List ArcPickSymbol) (source distance used : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) : steinerUnaryDecreasingArcMachine.Cfg :=
  ⟨label,(none,ok),arcPickTapes word source distance used out⟩

private def arcPickKeyCfg (key : ArcPickKey) (label : Option ArcPickLabel) (word : List ArcPickSymbol)
    (counter parked used : ℕ) (out : List ArcPickSymbol) (ok : Bool) : steinerUnaryDecreasingArcMachine.Cfg :=
  match key with
  | .source => arcPickCfg label word counter parked used out ok
  | .distance => arcPickCfg label word parked counter used out ok

private abbrev ArcPickRun (a b : steinerUnaryDecreasingArcMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryDecreasingArcMachine.step a (some b) time

private def arcPickOne {a b : steinerUnaryDecreasingArcMachine.Cfg}
    (move : steinerUnaryDecreasingArcMachine.step a = some b) : ArcPickRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def arcPickThen {a b c : steinerUnaryDecreasingArcMachine.Cfg} {x y : ℕ}
    (first : ArcPickRun a b x) (second : ArcPickRun b c y) : ArcPickRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def arcPickWithin {a b : steinerUnaryDecreasingArcMachine.Cfg} {x y : ℕ}
    (run : ArcPickRun a b x) (fits : x ≤ y) : ArcPickRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem arcPickUpdate0 (word : List ArcPickSymbol) (s d used : ℕ) (out next : List ArcPickSymbol) :
    Function.update (arcPickTapes word s d used out) 0 next = arcPickTapes next s d used out := by
  funext i
  fin_cases i <;> rfl

private theorem arcPickUpdate1 (word : List ArcPickSymbol) (s d used next : ℕ) (out : List ArcPickSymbol) :
    Function.update (arcPickTapes word s d used out) 1 (arcPickTallies next) = arcPickTapes word next d used out := by
  funext i
  fin_cases i <;> rfl

private theorem arcPickUpdate2 (word : List ArcPickSymbol) (s d used next : ℕ) (out : List ArcPickSymbol) :
    Function.update (arcPickTapes word s d used out) 2 (arcPickTallies next) = arcPickTapes word s next used out := by
  funext i
  fin_cases i <;> rfl

private theorem arcPickUpdate3 (word : List ArcPickSymbol) (s d used next : ℕ) (out : List ArcPickSymbol) :
    Function.update (arcPickTapes word s d used out) 3 (arcPickTallies next) = arcPickTapes word s d next out := by
  funext i
  fin_cases i <;> rfl

private theorem arcPickUpdate4 (word : List ArcPickSymbol) (s d used : ℕ) (out next : List ArcPickSymbol) :
    Function.update (arcPickTapes word s d used out) 4 next = arcPickTapes word s d used next := by
  funext i
  fin_cases i <;> rfl

/-- The prepared frame has two unary query keys and the same four-field
rows as the native graph-and-seed pairing stage. -/
def encodeSteinerUnaryDecreasingArcInput {N : ℕ} (rows : SteinerArcSeedPairRequest N)
    (source remaining : ℕ) (tail : List ArcPickSymbol) : List ArcPickSymbol :=
  arcPickTallies source++arcPickFieldEnd::
    (arcPickTallies remaining++arcPickFieldEnd::
      (encodeSteinerUnaryArcSeedPairedRows rows++steinerSeedIndexFieldEnd true::tail))

/-- Encode the matched destination, or an empty word when no row passes. -/
def steinerUnaryDecreasingArcAnswer {N : ℕ} (rows : SteinerArcSeedPairRequest N)
    (source remaining : ℕ) : List ArcPickSymbol :=
  match rows.find? (fun row => decide (source = row.1.1 ∧ row.2.1.val = remaining)) with
  | some row => arcPickTallies row.1.2++[arcPickFieldEnd]
  | none => []

private theorem arcPickCompareMore (key : ArcPickKey) (word : List ArcPickSymbol) (q parked used : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickKeyCfg key (some (.compare key)) (arcPickTally::word) (q+1) parked used out ok) =
      some (arcPickKeyCfg key (some (.compare key)) word q parked (used+1) out ok) := by
  cases key with
  | source =>
    change some (⟨some (.compare .source),(none,ok),
      Function.update (Function.update (Function.update (arcPickTapes (arcPickTally::word) (q+1) parked used out)
        0 word) 1 (arcPickTallies q)) 3 (arcPickTallies (used+1))⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0,arcPickUpdate1,arcPickUpdate3]
    rfl
  | distance =>
    change some (⟨some (.compare .distance),(none,ok),
      Function.update (Function.update (Function.update (arcPickTapes (arcPickTally::word) parked (q+1) used out)
        0 word) 2 (arcPickTallies q)) 3 (arcPickTallies (used+1))⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0,arcPickUpdate2,arcPickUpdate3]
    rfl

private theorem arcPickCompareTooLong (key : ArcPickKey) (word : List ArcPickSymbol) (parked used : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickKeyCfg key (some (.compare key)) (arcPickTally::word) 0 parked used out ok) =
      some (arcPickKeyCfg key (some (.compare key)) word 0 parked used out false) := by
  cases key with
  | source =>
    change some (⟨some (.compare .source),(none,false),
      Function.update (Function.update (arcPickTapes (arcPickTally::word) 0 parked used out) 0 word)
        1 (arcPickTallies 0)⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0,arcPickUpdate1]
    rfl
  | distance =>
    change some (⟨some (.compare .distance),(none,false),
      Function.update (Function.update (arcPickTapes (arcPickTally::word) parked 0 used out) 0 word)
        2 (arcPickTallies 0)⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0,arcPickUpdate2]
    rfl

private theorem arcPickCompareLast (key : ArcPickKey) (word : List ArcPickSymbol) (q parked used : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickKeyCfg key (some (.compare key)) (arcPickFieldEnd::word) q parked used out ok) =
      some (arcPickKeyCfg key (some (.restore key)) word q parked used out (ok && decide (q = 0))) := by
  have empty : (arcPickTallies q).head?.isNone = decide (q = 0) := by cases q <;> rfl
  cases key with
  | source =>
    let tapes := Function.update (arcPickTapes (arcPickFieldEnd::word) q parked used out) 0 word
    change some (⟨some (.restore .source),(none,ok && (tapes 1).head?.isNone),tapes⟩ :
      steinerUnaryDecreasingArcMachine.Cfg) = _
    simp only [tapes,arcPickUpdate0]
    change some (⟨some (.restore .source),(none,ok && (arcPickTallies q).head?.isNone),
      arcPickTapes word q parked used out⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [empty]
    rfl
  | distance =>
    let tapes := Function.update (arcPickTapes (arcPickFieldEnd::word) parked q used out) 0 word
    change some (⟨some (.restore .distance),(none,ok && (tapes 2).head?.isNone),tapes⟩ :
      steinerUnaryDecreasingArcMachine.Cfg) = _
    simp only [tapes,arcPickUpdate0]
    change some (⟨some (.restore .distance),(none,ok && (arcPickTallies q).head?.isNone),
      arcPickTapes word parked q used out⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [empty]
    rfl

private def arcPickCompare (key : ArcPickKey) (value q parked used : ℕ) (word out : List ArcPickSymbol) (ok : Bool) :
    ArcPickRun (arcPickKeyCfg key (some (.compare key)) (arcPickTallies value++arcPickFieldEnd::word) q parked used out ok)
      (arcPickKeyCfg key (some (.restore key)) word (q-value) parked (used+min value q) out (ok && decide (value=q)))
      (value+1) := by
  induction value generalizing q used ok with
  | zero =>
    have finish := arcPickOne (arcPickCompareLast key word q parked used out ok)
    simpa only [List.replicate_zero,List.nil_append,Nat.sub_zero,Nat.zero_min,Nat.add_zero,eq_comm] using finish
  | succ value ih =>
    let rest := arcPickTallies value++arcPickFieldEnd::word
    cases q with
    | zero =>
      have first := arcPickOne (arcPickCompareTooLong key rest parked used out ok)
      have all := arcPickThen first (ih 0 used false)
      simpa only [List.replicate_succ,List.cons_append,Nat.zero_sub,Nat.min_zero,Nat.add_zero,
        Nat.add_comm,Bool.false_and,Nat.succ_ne_zero,decide_false,Bool.and_false] using all
    | succ q =>
      have first := arcPickOne (arcPickCompareMore key rest q parked used out ok)
      have all := arcPickThen first (ih q (used+1) ok)
      have stored : used+1+min value q = used+min (value+1) (q+1) := by omega
      rw [stored] at all
      have equality : decide (value+1=q+1) = decide (value=q) := decide_eq_decide.mpr (by omega)
      simpa only [List.replicate_succ,List.cons_append,Nat.succ_sub_succ_eq_sub,equality,Nat.add_comm] using all

private theorem arcPickRestoreMore (key : ArcPickKey) (word : List ArcPickSymbol) (q parked used : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickKeyCfg key (some (.restore key)) word q parked (used+1) out ok) =
      some (arcPickKeyCfg key (some (.restore key)) word (q+1) parked used out ok) := by
  cases key with
  | source =>
    change some (⟨some (.restore .source),(none,ok),
      Function.update (Function.update (arcPickTapes word q parked (used+1) out) 3 (arcPickTallies used))
        1 (arcPickTallies (q+1))⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate3,arcPickUpdate1]
    rfl
  | distance =>
    change some (⟨some (.restore .distance),(none,ok),
      Function.update (Function.update (arcPickTapes word parked q (used+1) out) 3 (arcPickTallies used))
        2 (arcPickTallies (q+1))⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate3,arcPickUpdate2]
    rfl

private def arcPickRestoredCfg (key : ArcPickKey) (word : List ArcPickSymbol) (q parked : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) : steinerUnaryDecreasingArcMachine.Cfg :=
  match key with
  | .source => arcPickCfg (some .payload) word q parked 0 (arcPickFieldEnd::out) ok
  | .distance => arcPickCfg (some .rejections) word parked q 0 out ok

private theorem arcPickRestoreLast (key : ArcPickKey) (word : List ArcPickSymbol) (q parked : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step (arcPickKeyCfg key (some (.restore key)) word q parked 0 out ok) =
      some (arcPickRestoredCfg key word q parked out ok) := by
  cases key with
  | source =>
    change some (⟨some .payload,(none,ok),
      Function.update (Function.update (arcPickTapes word q parked 0 out) 3 (arcPickTallies 0)) 4
        (arcPickFieldEnd::out)⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate3,arcPickUpdate4]
    rfl
  | distance =>
    change some (⟨some .rejections,(none,ok),
      Function.update (arcPickTapes word parked q 0 out) 3 (arcPickTallies 0)⟩ :
        steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate3]
    rfl

private def arcPickRestore (key : ArcPickKey) (word : List ArcPickSymbol) (q parked used : ℕ)
    (out : List ArcPickSymbol) (ok : Bool) :
    ArcPickRun (arcPickKeyCfg key (some (.restore key)) word q parked used out ok)
      (arcPickRestoredCfg key word (q+used) parked out ok) (used+1) := by
  induction used generalizing q with
  | zero => exact arcPickOne (arcPickRestoreLast key word q parked out ok)
  | succ used ih =>
    have all := arcPickThen (arcPickOne (arcPickRestoreMore key word q parked used out ok)) (ih (q+1))
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using all

private def arcPickCompareRestore (key : ArcPickKey) (value q parked : ℕ) (word out : List ArcPickSymbol) (ok : Bool) :
    ArcPickRun (arcPickKeyCfg key (some (.compare key)) (arcPickTallies value++arcPickFieldEnd::word) q parked 0 out ok)
      (arcPickRestoredCfg key word q parked out (ok && decide (value=q))) (2*value+2) := by
  have compared := arcPickCompare key value q parked 0 word out ok
  rw [Nat.zero_add] at compared
  have restored := arcPickRestore key word (q-value) parked (min value q) out (ok && decide (value=q))
  have count : q-value+min value q = q := by omega
  rw [count] at restored
  exact arcPickWithin (arcPickThen compared restored) (by omega)

private theorem arcPickLoadMore (key : ArcPickKey) (word : List ArcPickSymbol) (q parked : ℕ) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickKeyCfg key (some (.loadKey key)) (arcPickTally::word) q parked 0 [] true) =
      some (arcPickKeyCfg key (some (.loadKey key)) word (q+1) parked 0 [] true) := by
  cases key with
  | source =>
    change some (⟨some (.loadKey .source),(none,true),
      Function.update (Function.update (arcPickTapes (arcPickTally::word) q parked 0 []) 0 word)
        1 (arcPickTallies (q+1))⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0,arcPickUpdate1]
    rfl
  | distance =>
    change some (⟨some (.loadKey .distance),(none,true),
      Function.update (Function.update (arcPickTapes (arcPickTally::word) parked q 0 []) 0 word)
        2 (arcPickTallies (q+1))⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0,arcPickUpdate2]
    rfl

private theorem arcPickLoadLast (key : ArcPickKey) (word : List ArcPickSymbol) (q parked : ℕ) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickKeyCfg key (some (.loadKey key)) (arcPickFieldEnd::word) q parked 0 [] true) =
      some (arcPickKeyCfg key (some (arcPickAfterLoad key)) word q parked 0 [] true) := by
  cases key with
  | source =>
    change some (⟨some (.loadKey .distance),(none,true),
      Function.update (arcPickTapes (arcPickFieldEnd::word) q parked 0 []) 0 word⟩ :
        steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0]
    rfl
  | distance =>
    change some (⟨some .choose,(none,true),Function.update (arcPickTapes (arcPickFieldEnd::word) parked q 0 [])
      0 word⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0]
    rfl

private def arcPickLoad (key : ArcPickKey) (value q parked : ℕ) (word : List ArcPickSymbol) :
    ArcPickRun (arcPickKeyCfg key (some (.loadKey key)) (arcPickTallies value++arcPickFieldEnd::word) q parked 0 [] true)
      (arcPickKeyCfg key (some (arcPickAfterLoad key)) word (q+value) parked 0 [] true) (value+1) := by
  induction value generalizing q with
  | zero => exact arcPickOne (arcPickLoadLast key word q parked)
  | succ value ih =>
    have first := arcPickOne (arcPickLoadMore key (arcPickTallies value++arcPickFieldEnd::word) q parked)
    simpa only [List.replicate_succ,List.cons_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      arcPickThen first (ih (q+1))

private theorem arcPickChooseRow (value : ℕ) (word : List ArcPickSymbol) (s d : ℕ) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickCfg (some .choose) (arcPickTallies value++arcPickFieldEnd::word) s d 0 [] true) =
      some (arcPickCfg (some (.compare .source)) (arcPickTallies value++arcPickFieldEnd::word) s d 0 [] true) := by
  cases value <;> rfl

private theorem arcPickChooseEnd (word : List ArcPickSymbol) (s d : ℕ) :
    steinerUnaryDecreasingArcMachine.step
      (arcPickCfg (some .choose) (steinerSeedIndexFieldEnd true::word) s d 0 [] true) =
      some (arcPickCfg (some .drain) (steinerSeedIndexFieldEnd true::word) s d 0 [] true) := rfl

private theorem arcPickPayloadMore (word out : List ArcPickSymbol) (s d : ℕ) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step (arcPickCfg (some .payload) (arcPickTally::word) s d 0 out ok) =
      some (arcPickCfg (some .payload) word s d 0 (arcPickTally::out) ok) := by
  change some (⟨some .payload,(none,ok),
    Function.update (Function.update (arcPickTapes (arcPickTally::word) s d 0 out) 0 word) 4 (arcPickTally::out)⟩ :
      steinerUnaryDecreasingArcMachine.Cfg) = _
  rw [arcPickUpdate0,arcPickUpdate4]
  rfl

private theorem arcPickPayloadLast (word out : List ArcPickSymbol) (s d : ℕ) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step (arcPickCfg (some .payload) (arcPickFieldEnd::word) s d 0 out ok) =
      some (arcPickCfg (some (.compare .distance)) word s d 0 out ok) := by
  change some (⟨some (.compare .distance),(none,ok),Function.update (arcPickTapes (arcPickFieldEnd::word) s d 0 out)
    0 word⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
  rw [arcPickUpdate0]
  rfl

private def arcPickPayload (value : ℕ) (word out : List ArcPickSymbol) (s d : ℕ) (ok : Bool) :
    ArcPickRun (arcPickCfg (some .payload) (arcPickTallies value++arcPickFieldEnd::word) s d 0 out ok)
      (arcPickCfg (some (.compare .distance)) word s d 0 (arcPickTallies value++out) ok) (value+1) := by
  induction value generalizing out with
  | zero => exact arcPickOne (arcPickPayloadLast word out s d ok)
  | succ value ih =>
    have first := arcPickOne (arcPickPayloadMore (arcPickTallies value++arcPickFieldEnd::word) out s d ok)
    have all := arcPickThen first (ih (arcPickTally::out))
    have ending : arcPickTallies value++arcPickTally::out = arcPickTallies (value+1)++out := by
      simp only [arcPickTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [ending] at all
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using all

private def arcPickDecision (ok : Bool) : ArcPickLabel := if ok then .drain else .discard

private theorem arcPickRejectMore (word out : List ArcPickSymbol) (s d : ℕ) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step (arcPickCfg (some .rejections) (arcPickFieldEnd::word) s d 0 out ok) =
      some (arcPickCfg (some .rejections) word s d 0 out ok) := by
  change some (⟨some .rejections,(none,ok),Function.update (arcPickTapes (arcPickFieldEnd::word) s d 0 out) 0 word⟩ :
      steinerUnaryDecreasingArcMachine.Cfg) = _
  rw [arcPickUpdate0]
  rfl

private theorem arcPickRejectLast (word out : List ArcPickSymbol) (s d : ℕ) (ok : Bool) :
    steinerUnaryDecreasingArcMachine.step (arcPickCfg (some .rejections) (arcPickRowEnd::word) s d 0 out ok) =
      some (arcPickCfg (some (arcPickDecision ok)) word s d 0 out true) := by
  cases ok with
  | false =>
    change some (⟨some .discard,(none,true),Function.update (arcPickTapes (arcPickRowEnd::word) s d 0 out) 0 word⟩ :
      steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0]
    rfl
  | true =>
    change some (⟨some .drain,(none,true),Function.update (arcPickTapes (arcPickRowEnd::word) s d 0 out) 0 word⟩ :
      steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate0]
    rfl

private def arcPickRejections (count : ℕ) (word out : List ArcPickSymbol) (s d : ℕ) (ok : Bool) :
    ArcPickRun (arcPickCfg (some .rejections) (List.replicate count arcPickFieldEnd++arcPickRowEnd::word) s d 0 out ok)
      (arcPickCfg (some (arcPickDecision ok)) word s d 0 out true) (count+1) := by
  induction count with
  | zero => exact arcPickOne (arcPickRejectLast word out s d ok)
  | succ count ih =>
    have move := arcPickRejectMore (List.replicate count arcPickFieldEnd++arcPickRowEnd::word) out s d ok
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using arcPickThen (arcPickOne move) ih

private def arcPickDiscard (word out : List ArcPickSymbol) (s d : ℕ) :
    ArcPickRun (arcPickCfg (some .discard) word s d 0 out true) (arcPickCfg (some .choose) word s d 0 [] true)
      (out.length+1) := by
  induction out with
  | nil =>
    apply arcPickOne
    change some (⟨some .choose,(none,true),Function.update (arcPickTapes word s d 0 []) 4 []⟩ :
        steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate4]
    rfl
  | cons first out ih =>
    have move : steinerUnaryDecreasingArcMachine.step (arcPickCfg (some .discard) word s d 0 (first::out) true) =
        some (arcPickCfg (some .discard) word s d 0 out true) := by
      change some (⟨some .discard,(none,true),Function.update (arcPickTapes word s d 0 (first::out)) 4 out⟩ :
          steinerUnaryDecreasingArcMachine.Cfg) = _
      rw [arcPickUpdate4]
      rfl
    simpa only [List.length_cons,Nat.add_comm] using arcPickThen (arcPickOne move) ih

private def arcPickClearDistance (d : ℕ) (out : List ArcPickSymbol) :
    ArcPickRun (arcPickCfg (some (.clear .distance)) [] 0 d 0 out true) (arcPickCfg none [] 0 0 0 out true) (d+1) := by
  induction d with
  | zero =>
    apply arcPickOne
    change some (⟨none,(none,true),Function.update (arcPickTapes [] 0 0 0 out) 2 (arcPickTallies 0)⟩ :
        steinerUnaryDecreasingArcMachine.Cfg) = _
    rw [arcPickUpdate2]
    rfl
  | succ d ih =>
    have move : steinerUnaryDecreasingArcMachine.step (arcPickCfg (some (.clear .distance)) [] 0 (d+1) 0 out true) =
        some (arcPickCfg (some (.clear .distance)) [] 0 d 0 out true) := by
      change some (⟨some (.clear .distance),(none,true),Function.update (arcPickTapes [] 0 (d+1) 0 out)
        2 (arcPickTallies d)⟩ : steinerUnaryDecreasingArcMachine.Cfg) = _
      rw [arcPickUpdate2]
      rfl
    simpa only [Nat.add_comm] using arcPickThen (arcPickOne move) ih

private def arcPickClearSource (s d : ℕ) (out : List ArcPickSymbol) :
    ArcPickRun (arcPickCfg (some (.clear .source)) [] s d 0 out true) (arcPickCfg none [] 0 0 0 out true) (s+d+2) := by
  induction s with
  | zero =>
    have move : steinerUnaryDecreasingArcMachine.step (arcPickCfg (some (.clear .source)) [] 0 d 0 out true) =
        some (arcPickCfg (some (.clear .distance)) [] 0 d 0 out true) := by
      change some (⟨some (.clear .distance),(none,true),Function.update (arcPickTapes [] 0 d 0 out) 1 (arcPickTallies 0)⟩ :
          steinerUnaryDecreasingArcMachine.Cfg) = _
      rw [arcPickUpdate1]
      rfl
    simpa only [Nat.zero_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      arcPickThen (arcPickOne move) (arcPickClearDistance d out)
  | succ s ih =>
    have move : steinerUnaryDecreasingArcMachine.step (arcPickCfg (some (.clear .source)) [] (s+1) d 0 out true) =
        some (arcPickCfg (some (.clear .source)) [] s d 0 out true) := by
      change some (⟨some (.clear .source),(none,true),Function.update (arcPickTapes [] (s+1) d 0 out) 1 (arcPickTallies s)⟩ :
          steinerUnaryDecreasingArcMachine.Cfg) = _
      rw [arcPickUpdate1]
      rfl
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using arcPickThen (arcPickOne move) ih

private def arcPickDrain (word out : List ArcPickSymbol) (s d : ℕ) :
    ArcPickRun (arcPickCfg (some .drain) word s d 0 out true) (arcPickCfg none [] 0 0 0 out true) (word.length+s+d+3) := by
  induction word with
  | nil =>
    have move : steinerUnaryDecreasingArcMachine.step (arcPickCfg (some .drain) [] s d 0 out true) =
        some (arcPickCfg (some (.clear .source)) [] s d 0 out true) := by
      change some (⟨some (.clear .source),(none,true),Function.update (arcPickTapes [] s d 0 out) 0 []⟩ :
          steinerUnaryDecreasingArcMachine.Cfg) = _
      rw [arcPickUpdate0]
      rfl
    simpa only [List.length_nil,Nat.zero_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      arcPickThen (arcPickOne move) (arcPickClearSource s d out)
  | cons first word ih =>
    have move : steinerUnaryDecreasingArcMachine.step (arcPickCfg (some .drain) (first::word) s d 0 out true) =
        some (arcPickCfg (some .drain) word s d 0 out true) := by
      change some (⟨some .drain,(none,true),Function.update (arcPickTapes (first::word) s d 0 out) 0 word⟩ :
          steinerUnaryDecreasingArcMachine.Cfg) = _
      rw [arcPickUpdate0]
      rfl
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using arcPickThen (arcPickOne move) ih

theorem encodeSteinerUnaryDecreasingArcRows_cons {N : ℕ} (u v : ℕ) (value : Fin N) (rejections : ℕ)
    (rows : SteinerArcSeedPairRequest N) :
    encodeSteinerUnaryArcSeedPairedRows (((u,v),(value,rejections))::rows) =
      arcPickTallies u++arcPickFieldEnd::
        (arcPickTallies v++arcPickFieldEnd::
          (arcPickTallies value.val++arcPickFieldEnd::
            (List.replicate rejections arcPickFieldEnd++arcPickRowEnd::encodeSteinerUnaryArcSeedPairedRows rows))) := by
  have endpoints : (encodeSteinerUnaryArcRows [(u,v)]).map steinerGraphSeedWordSymbol =
      arcPickTallies u++arcPickFieldEnd::(arcPickTallies v++[arcPickFieldEnd]) := by
    simp only [encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.map_cons]
    rfl
  have record : encodeSteinerSeedIndexUnaryField [(value,rejections)] =
      arcPickTallies value.val++arcPickFieldEnd::(List.replicate rejections arcPickFieldEnd++[arcPickRowEnd]) := by
    simp only [encodeSteinerSeedIndexUnaryField,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  change (((encodeSteinerUnaryArcRows [(u,v)]).map steinerGraphSeedWordSymbol)++
      encodeSteinerSeedIndexUnaryField [(value,rejections)])++encodeSteinerUnaryArcSeedPairedRows rows = _
  rw [endpoints,record]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

private def arcPickTrial (u v value rejections s d : ℕ) (word : List ArcPickSymbol) :
    let payload := arcPickTallies v++[arcPickFieldEnd]
    let source := arcPickTallies u++arcPickFieldEnd::
      (arcPickTallies v++arcPickFieldEnd::
        (arcPickTallies value++arcPickFieldEnd::(List.replicate rejections arcPickFieldEnd++arcPickRowEnd::word)))
    ArcPickRun (arcPickCfg (some .choose) source s d 0 [] true)
      (arcPickCfg (some (arcPickDecision (decide (s=u ∧ value=d)))) word s d 0 payload true)
      (2*u+v+2*value+rejections+7) := by
  let rejs := List.replicate rejections arcPickFieldEnd++arcPickRowEnd::word
  let score := arcPickTallies value++arcPickFieldEnd::rejs
  let dest := arcPickTallies v++arcPickFieldEnd::score
  let payload := arcPickTallies v++[arcPickFieldEnd]
  have chosen := arcPickOne (arcPickChooseRow u dest s d)
  have source := arcPickCompareRestore .source u s d dest [] true
  have target := arcPickPayload v score [arcPickFieldEnd] s d (true && decide (u=s))
  have test := arcPickCompareRestore .distance value d s rejs payload (true && decide (u=s))
  have result := arcPickRejections rejections word payload s d ((true && decide (u=s)) && decide (value=d))
  have run := arcPickThen (arcPickThen (arcPickThen (arcPickThen chosen source) target) test) result
  have success : ((true && decide (u=s)) && decide (value=d)) = decide (s=u ∧ value=d) := by
    have first : decide (u=s) = decide (s=u) := decide_eq_decide.mpr eq_comm
    rw [first]
    by_cases equalSource : s=u <;> by_cases equalValue : value=d <;> simp [equalSource,equalValue]
  rw [success] at run
  exact arcPickWithin run (by omega)

private def arcPickRows {N : ℕ} (rows : SteinerArcSeedPairRequest N) (s d : ℕ) (tail : List ArcPickSymbol) :
    let word := encodeSteinerUnaryArcSeedPairedRows rows++steinerSeedIndexFieldEnd true::tail
    ArcPickRun (arcPickCfg (some .choose) word s d 0 [] true)
      (arcPickCfg none [] 0 0 0 (steinerUnaryDecreasingArcAnswer rows s d) true)
      (4*word.length+s+d+5) := by
  induction rows with
  | nil =>
    have choose := arcPickOne (arcPickChooseEnd tail s d)
    have finish := arcPickThen choose (arcPickDrain (steinerSeedIndexFieldEnd true::tail) [] s d)
    exact arcPickWithin finish (by change 1+(tail.length+1+s+d+3) ≤ 4*(tail.length+1)+s+d+5; omega)
  | cons row rows ih =>
    obtain ⟨⟨u,v⟩,score,rejections⟩ := row
    let payload := arcPickTallies v++[arcPickFieldEnd]
    let word := encodeSteinerUnaryArcSeedPairedRows rows++steinerSeedIndexFieldEnd true::tail
    have trial := arcPickTrial u v score.val rejections s d word
    dsimp only
    rw [encodeSteinerUnaryDecreasingArcRows_cons,List.append_assoc,List.cons_append,List.append_assoc,List.cons_append,
      List.append_assoc,List.cons_append,List.append_assoc,List.cons_append]
    by_cases hit : s=u ∧ score.val=d
    · have next : arcPickDecision (decide (s=u ∧ score.val=d)) = .drain := by simp [arcPickDecision,hit]
      rw [next] at trial
      have answer : steinerUnaryDecreasingArcAnswer (((u,v),(score,rejections))::rows) s d = payload := by
        unfold steinerUnaryDecreasingArcAnswer
        rw [List.find?_cons,decide_eq_true hit]
      rw [answer]
      have final := arcPickThen trial (arcPickDrain word payload s d)
      apply arcPickWithin final
      simp only [word,List.length_append,List.length_replicate,List.length_cons]
      omega
    · have next : arcPickDecision (decide (s=u ∧ score.val=d)) = .discard := by simp [arcPickDecision,hit]
      rw [next] at trial
      have answer : steinerUnaryDecreasingArcAnswer (((u,v),(score,rejections))::rows) s d =
          steinerUnaryDecreasingArcAnswer rows s d := by
        unfold steinerUnaryDecreasingArcAnswer
        rw [List.find?_cons,decide_eq_false hit]
      rw [answer]
      have final := arcPickThen (arcPickThen trial (arcPickDiscard word payload s d)) ih
      apply arcPickWithin final
      simp only [payload,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega

private theorem arcPickInit (word : List ArcPickSymbol) :
    initList steinerUnaryDecreasingArcMachine word = arcPickCfg (some (.loadKey .source)) word 0 0 0 [] true := by
  apply congrArg (fun stk : Fin 5 → List ArcPickSymbol =>
    (⟨some (.loadKey .source),(none,true),stk⟩ : steinerUnaryDecreasingArcMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem arcPickHalt (word : List ArcPickSymbol) :
    haltList steinerUnaryDecreasingArcMachine word = arcPickCfg none [] 0 0 0 word true := by
  apply congrArg (fun stk : Fin 5 → List ArcPickSymbol =>
    (⟨none,(none,true),stk⟩ : steinerUnaryDecreasingArcMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The first exact key match is returned in linear time. The remaining
rows and trailer are consumed, and the working counters clear. -/
noncomputable def steinerUnaryDecreasingArcMachine_run {N : ℕ} (rows : SteinerArcSeedPairRequest N)
    (s d : ℕ) (tail : List ArcPickSymbol) :
    let input := encodeSteinerUnaryDecreasingArcInput rows s d tail
    TM2OutputsInTime steinerUnaryDecreasingArcMachine input (some (steinerUnaryDecreasingArcAnswer rows s d))
      (4*input.length) := by
  let word := encodeSteinerUnaryArcSeedPairedRows rows++steinerSeedIndexFieldEnd true::tail
  have source := arcPickLoad .source s 0 0 (arcPickTallies d++arcPickFieldEnd::word)
  have distance := arcPickLoad .distance d 0 s word
  simp only [Nat.zero_add] at source distance
  have run := arcPickThen (arcPickThen source distance) (arcPickRows rows s d tail)
  change ArcPickRun (initList steinerUnaryDecreasingArcMachine _)
    (haltList steinerUnaryDecreasingArcMachine _) _
  rw [arcPickInit,arcPickHalt]
  apply arcPickWithin run
  simp only [encodeSteinerUnaryDecreasingArcInput,List.length_append,List.length_replicate,List.length_cons]
  omega

/-- Decorate the supplied arc order with the exact distance of each
destination to the requested target. The last field is zero. -/
def steinerUnaryDecreasingArcRows {n : ℕ} (G : Arcs (Fin n)) (arcs : List (Fin n × Fin n)) (target : Fin n) :
    SteinerArcSeedPairRequest (n+2) :=
  arcs.map fun (u,v) =>
    ((u.val,v.val),(⟨hops G v target,by
      have bounded := steinerHops_le_cap G v target
      rw [Fintype.card_fin] at bounded
      omega⟩,0))

/-- In a hop-decorated graph frame, the native destination is that of
the first chosen arc in the source distance-column reconstruction. -/
theorem steinerUnaryDecreasingArcAnswer_source {n : ℕ} (G : Arcs (Fin n)) (arcs : List (Fin n × Fin n))
    (source target : Fin n) (remaining : ℕ) :
    steinerUnaryDecreasingArcAnswer (steinerUnaryDecreasingArcRows G arcs target) source.val remaining =
      ((steinerFindDecreasingArc arcs (fun v => hops G v target) source remaining).map
        (fun edge => arcPickTallies edge.2.val++[arcPickFieldEnd])).getD [] := by
  unfold steinerUnaryDecreasingArcAnswer steinerUnaryDecreasingArcRows steinerFindDecreasingArc
  rw [List.find?_map]
  have same : ∀ edge : Fin n × Fin n, (source.val = edge.1.val ∧ hops G edge.2 target = remaining) ↔
      (source = edge.1 ∧ hops G edge.2 target = remaining) := by
    intro edge
    rw [Fin.val_eq_val]
  have keys : arcs.find? (fun edge => decide (source.val = edge.1.val ∧ hops G edge.2 target = remaining)) =
      arcs.find? (fun edge => decide (source = edge.1 ∧ hops G edge.2 target = remaining)) :=
    List.find?_congr (fun edge _ => decide_eq_decide.mpr (same edge))
  simp only [Function.comp_def]
  rw [keys]
  cases arcs.find? (fun edge => decide (source = edge.1 ∧ hops G edge.2 target = remaining)) <;> rfl

/-- The native route-step certificate uses the exact hop scores of the
supplied graph in the same arc order as the source reconstruction. -/
noncomputable def steinerUnaryDecreasingArcMachine_graph {n : ℕ} (G : Arcs (Fin n)) (arcs : List (Fin n × Fin n))
    (source target : Fin n) (remaining : ℕ) (tail : List ArcPickSymbol) :
    let input := encodeSteinerUnaryDecreasingArcInput (steinerUnaryDecreasingArcRows G arcs target) source.val remaining tail
    TM2OutputsInTime steinerUnaryDecreasingArcMachine input
      (some (((steinerFindDecreasingArc arcs (fun v => hops G v target) source remaining).map
        (fun edge => arcPickTallies edge.2.val++[arcPickFieldEnd])).getD [])) (4*input.length) := by
  simpa only [steinerUnaryDecreasingArcAnswer_source] using
    steinerUnaryDecreasingArcMachine_run (steinerUnaryDecreasingArcRows G arcs target) source.val remaining tail

/-- The native transition polynomial is linear in the prepared frame length. -/
noncomputable def steinerUnaryDecreasingArcMachine_polytime (N : ℕ) :
    TM2ComputableInPolyTime
      (fun input : SteinerArcSeedPairRequest N × ℕ × ℕ × List ArcPickSymbol =>
        encodeSteinerUnaryDecreasingArcInput input.1 input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryDecreasingArcAnswer input.1 input.2.1 input.2.2.1) where
  tm := steinerUnaryDecreasingArcMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 4*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryDecreasingArcMachine_run input.1 input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
