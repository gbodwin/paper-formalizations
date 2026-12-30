import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestArcHeaderMachine

/-! Decode two original forest ranks and deliver the exact two-vertex frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RankPairSymbol := SteinerForestArcHeaderSymbol
private def rankPairBoundary : RankPairSymbol := Sum.inl ()

/-- Place the two canonical unary rank frames in order, separated outside the unary alphabet. -/
def encodeSteinerUnaryForestRankPair (height : ℕ) (input : ℕ × ℕ × ℕ) : List SteinerForestArcHeaderSymbol :=
  (encodeSteinerUnaryForestVertexInput height input.1 input.2.1).map Sum.inr ++
    rankPairBoundary :: (encodeSteinerUnaryForestVertexInput height input.1 input.2.2).map Sum.inr

/-- Decode both vertices and retain their order in the exact arc header input format. -/
def steinerUnaryForestRankPairAnswer (height : ℕ) (input : ℕ × ℕ × ℕ) : List SteinerForestArcHeaderSymbol :=
  (steinerUnaryForestVertexAnswer height input.1 input.2.1).map Sum.inr ++
    rankPairBoundary :: (steinerUnaryForestVertexAnswer height input.1 input.2.2).map Sum.inr

private abbrev RankPairVertex := steinerUnaryForestVertexDecodeMachine
private instance : Fintype RankPairVertex.Λ := RankPairVertex.ΛFin
private instance : Fintype RankPairVertex.σ := RankPairVertex.σFin

private inductive RankPairLabel where
  | split | restore | left (label : RankPairVertex.Λ) | archive | right (label : RankPairVertex.Λ) | emit
  deriving Fintype

private abbrev RankPairRegister := Option RankPairSymbol × RankPairVertex.σ
private abbrev RankPairTapes := Fin 25 → List RankPairSymbol
private abbrev RankPairCode := StackMachineTag.Program (Fin 25) RankPairSymbol RankPairLabel RankPairRegister

private def rankPairRecord (value : Option RankPairSymbol) : RankPairRegister := (value,RankPairVertex.initialState)
private def rankPairInitial : RankPairRegister := rankPairRecord none

private def rankPairLeftSlots : Fin 22 ↪ Fin 25 where
  toFun slot := slot.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 25 → ℕ) same)

private def rankPairRightSlots : Fin 22 ↪ Fin 25 where
  toFun slot := if slot = 17 then 22 else slot.castLE (by decide)
  inj' := by
    intro i j same
    by_cases left : i = 17 <;> by_cases right : j = 17
    · exact left.trans right.symm
    · have bad := congrArg (Fin.val : Fin 25 → ℕ) same
      simp only [left,right,ite_true,ite_false,Fin.val_castLE] at bad
      change 22 = j.val at bad
      omega
    · have bad := congrArg (Fin.val : Fin 25 → ℕ) same
      simp only [left,right,ite_true,ite_false,Fin.val_castLE] at bad
      change i.val = 22 at bad
      omega
    · apply Fin.ext
      simpa only [left,right,ite_false,Fin.val_castLE] using congrArg (Fin.val : Fin 25 → ℕ) same

private def rankPairTag (right : Bool) :
    StackMachineTag (Option Bool) RankPairSymbol RankPairVertex.Λ RankPairLabel RankPairVertex.σ RankPairRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeLabel := if right then .right else .left
  writeRegister register := (none,register)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private inductive RankPairMove where
  | split | restore | archive | emit

private def rankPairSource : RankPairMove → Fin 25
  | .split => 22
  | .restore => 23
  | .archive => 21
  | .emit => 24

private def rankPairDestination : RankPairMove → Fin 25
  | .split => 23
  | .restore => 17
  | .archive => 24
  | .emit => 21

private def rankPairBefore : RankPairMove → RankPairLabel
  | .split => .split
  | .restore => .restore
  | .archive => .archive
  | .emit => .emit

private def rankPairAfter : RankPairMove → Option RankPairLabel
  | .split => some .restore
  | .restore => some (.left RankPairVertex.main)
  | .archive => some (.right RankPairVertex.main)
  | .emit => none

private def rankPairMove (phase : RankPairMove) : StackPrefixMove (Fin 25) RankPairSymbol RankPairLabel RankPairRegister where
  source := rankPairSource phase
  destination := rankPairDestination phase
  apart := by cases phase <;> decide
  delimiter := match phase with | .split => some rankPairBoundary | _ => none
  insert := match phase with | .archive => [rankPairBoundary] | _ => []
  again := rankPairBefore phase
  after := rankPairAfter phase
  initial := rankPairInitial
  record := rankPairRecord
  read := Prod.fst
  read_record _ := rfl

private def rankPairProgram : RankPairLabel → RankPairCode
  | .split => (rankPairMove .split).code
  | .restore => (rankPairMove .restore).code
  | .left label => StackIndexEmbedding.statement rankPairLeftSlots
      ((rankPairTag false).returningStatement .archive (RankPairVertex.m label))
  | .archive => (rankPairMove .archive).code
  | .right label => StackIndexEmbedding.statement rankPairRightSlots
      ((rankPairTag true).returningStatement .emit (RankPairVertex.m label))
  | .emit => (rankPairMove .emit).code

/-- Run both native vertex decoders and join their intact output words on one tape. -/
abbrev steinerUnaryForestRankPairMachine : FinTM2 where
  K := Fin 25
  k₀ := 22
  k₁ := 21
  Γ _ := RankPairSymbol
  Λ := RankPairLabel
  σ := RankPairRegister
  m := rankPairProgram
  main := .split
  initialState := rankPairInitial

private def rankPairOuter (raw reversed archive : List RankPairSymbol) : RankPairTapes :=
  Function.update (Function.update (Function.update (fun _ => []) 22 raw) 23 reversed) 24 archive

private def rankPairTapes (raw reversed archive ready decoded : List RankPairSymbol) : RankPairTapes :=
  Function.update (Function.update (rankPairOuter raw reversed archive) 17 ready) 21 decoded

private def rankPairCfg (label : Option RankPairLabel) (raw reversed archive ready decoded : List RankPairSymbol) :
    steinerUnaryForestRankPairMachine.Cfg :=
  ⟨label,rankPairInitial,rankPairTapes raw reversed archive ready decoded⟩

private abbrev RankPairRun (a b : steinerUnaryForestRankPairMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestRankPairMachine.step a (some b) time

private def rankPairThen {a b c : steinerUnaryForestRankPairMachine.Cfg} {x y : ℕ}
    (first : RankPairRun a b x) (next : RankPairRun b c y) : RankPairRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def rankPairWithin {a b : steinerUnaryForestRankPairMachine.Cfg} {x y : ℕ}
    (run : RankPairRun a b x) (fits : x ≤ y) : RankPairRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem rankPairInit (word : List RankPairSymbol) :
    initList steinerUnaryForestRankPairMachine word = rankPairCfg (some .split) word [] [] [] [] := by
  apply congrArg (fun tapes : RankPairTapes =>
    (⟨some .split,rankPairInitial,tapes⟩ : steinerUnaryForestRankPairMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem rankPairDone (word : List RankPairSymbol) :
    haltList steinerUnaryForestRankPairMachine word = rankPairCfg none [] [] [] [] word := by
  apply congrArg (fun tapes : RankPairTapes => (⟨none,rankPairInitial,tapes⟩ : steinerUnaryForestRankPairMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem rankPairMoveCode (phase : RankPairMove) :
    rankPairProgram (rankPairMove phase).again = (rankPairMove phase).code := by cases phase <;> rfl

private def rankPairTransferAll (phase : RankPairMove) (word : List RankPairSymbol) (before after : RankPairTapes)
    (input : before (rankPairSource phase) = word) (noDelimiter : (rankPairMove phase).delimiter = none)
    (output : (rankPairMove phase).afterTapes word [] before = after) :
    RankPairRun ⟨some (rankPairBefore phase),rankPairInitial,before⟩ ⟨rankPairAfter phase,rankPairInitial,after⟩ (word.length+1) := by
  have moved := (rankPairMove phase).runAll (rankPairMoveCode phase) word before input noDelimiter
  rw [output] at moved
  exact moved

private def rankPairPrepare (first second : List (Option Bool)) :
    let F := first.map (Sum.inr : Option Bool → RankPairSymbol)
    let S := second.map (Sum.inr : Option Bool → RankPairSymbol)
    RankPairRun (rankPairCfg (some .split) (F++rankPairBoundary::S) [] [] [] [])
      (rankPairCfg (some (.left RankPairVertex.main)) S [] [] F []) (2*first.length+2) := by
  let F := first.map (Sum.inr : Option Bool → RankPairSymbol)
  let S := second.map (Sum.inr : Option Bool → RankPairSymbol)
  let start := rankPairTapes (F++rankPairBoundary::S) [] [] [] []
  let middle := rankPairTapes S F.reverse [] [] []
  let part := rankPairMove .split
  have allowed (value : RankPairSymbol) (present : value ∈ F) : part.accept (some value) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have split := part.run (host := rankPairProgram) rfl F (rankPairBoundary::S) start rfl allowed rfl
  have stored : part.afterTapes F (rankPairBoundary::S) start = middle := by
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  rw [stored] at split
  have restore := rankPairTransferAll .restore F.reverse middle (rankPairTapes S [] [] F []) rfl rfl (by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse _))
  rw [List.length_reverse] at restore
  have size : F.length = first.length := List.length_map _
  rw [size] at split restore
  exact rankPairWithin (rankPairThen split restore) (by omega)

private def rankPairArchiveRun (second firstAnswer : List RankPairSymbol) :
    RankPairRun (rankPairCfg (some .archive) second [] [] [] firstAnswer)
      (rankPairCfg (some (.right RankPairVertex.main)) second [] (rankPairBoundary::firstAnswer.reverse) [] [])
      (firstAnswer.length+1) := by
  refine rankPairTransferAll .archive firstAnswer (rankPairTapes second [] [] [] firstAnswer)
    (rankPairTapes second [] (rankPairBoundary::firstAnswer.reverse) [] []) rfl rfl ?_
  funext i
  fin_cases i <;> first | rfl | exact congrArg (List.cons rankPairBoundary) (List.append_nil _)

private def rankPairEmitRun (first second : List RankPairSymbol) :
    RankPairRun (rankPairCfg (some .emit) [] [] (rankPairBoundary::first.reverse) [] second)
      (rankPairCfg none [] [] [] [] (first++rankPairBoundary::second)) (first.length+2) := by
  let archive := rankPairBoundary::first.reverse
  have move := rankPairTransferAll .emit archive (rankPairTapes [] [] archive [] second)
    (rankPairTapes [] [] [] [] (first++rankPairBoundary::second)) rfl rfl (by
      funext i
      fin_cases i <;> first
      | rfl
      | change archive.reverse++second = first++rankPairBoundary::second
        simp only [archive,List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append])
  have size : archive.length = first.length+1 := by simp only [archive,List.length_cons,List.length_reverse]
  rw [size] at move
  exact rankPairWithin move (by omega)

private noncomputable def rankPairDecodeLeft (height n rank : ℕ) (second : List RankPairSymbol) :
    let input := encodeSteinerUnaryForestVertexInput height n rank
    let answer := steinerUnaryForestVertexAnswer height n rank
    RankPairRun (rankPairCfg (some (.left RankPairVertex.main)) second [] [] (input.map Sum.inr) [])
      (rankPairCfg (some .archive) second [] [] [] (answer.map Sum.inr))
      (steinerUnaryForestVertexDecodeTime height input.length) := by
  let input := encodeSteinerUnaryForestVertexInput height n rank
  let answer := steinerUnaryForestVertexAnswer height n rank
  let extra := rankPairOuter second [] []
  let tag := rankPairTag false
  have vacant (i : Fin 22) : extra (rankPairLeftSlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton rankPairLeftSlots tag .archive extra vacant
    (initList RankPairVertex input) 17 input (.left RankPairVertex.main) rankPairInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton rankPairLeftSlots tag .archive extra vacant
    (haltList RankPairVertex answer) 21 answer .archive rankPairInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rankPairLeftSlots tag .archive extra
    (base := RankPairVertex.m) (host := rankPairProgram) (fun _ => rfl)
    (steinerUnaryForestVertexDecodeMachine_run height n rank)
  rw [first,last] at run
  have entered : Function.update extra (rankPairLeftSlots 17) (input.map tag.writeSymbol) =
      rankPairTapes second [] [] (input.map Sum.inr) [] := by
    funext slot
    fin_cases slot <;> rfl
  have exited : Function.update extra (rankPairLeftSlots 21) (answer.map tag.writeSymbol) =
      rankPairTapes second [] [] [] (answer.map Sum.inr) := by
    funext slot
    fin_cases slot <;> rfl
  rw [entered,exited] at run
  exact run

private noncomputable def rankPairDecodeRight (height n rank : ℕ) (archive : List RankPairSymbol) :
    let input := encodeSteinerUnaryForestVertexInput height n rank
    let answer := steinerUnaryForestVertexAnswer height n rank
    RankPairRun (rankPairCfg (some (.right RankPairVertex.main)) (input.map Sum.inr) [] archive [] [])
      (rankPairCfg (some .emit) [] [] archive [] (answer.map Sum.inr))
      (steinerUnaryForestVertexDecodeTime height input.length) := by
  let input := encodeSteinerUnaryForestVertexInput height n rank
  let answer := steinerUnaryForestVertexAnswer height n rank
  let extra := rankPairOuter [] [] archive
  let tag := rankPairTag true
  have vacant (i : Fin 22) : extra (rankPairRightSlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton rankPairRightSlots tag .emit extra vacant
    (initList RankPairVertex input) 17 input (.right RankPairVertex.main) rankPairInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton rankPairRightSlots tag .emit extra vacant
    (haltList RankPairVertex answer) 21 answer .emit rankPairInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rankPairRightSlots tag .emit extra
    (base := RankPairVertex.m) (host := rankPairProgram) (fun _ => rfl)
    (steinerUnaryForestVertexDecodeMachine_run height n rank)
  rw [first,last] at run
  have entered : Function.update extra (rankPairRightSlots 17) (input.map tag.writeSymbol) =
      rankPairTapes (input.map Sum.inr) [] archive [] [] := by
    funext slot
    fin_cases slot <;> rfl
  have exited : Function.update extra (rankPairRightSlots 21) (answer.map tag.writeSymbol) =
      rankPairTapes [] [] archive [] (answer.map Sum.inr) := by
    funext slot
    fin_cases slot <;> rfl
  rw [entered,exited] at run
  exact run

private theorem rankPairRawLength (height n rank : ℕ) :
    (encodeSteinerUnaryForestVertexInput height n rank).length = n+height+rank+2 := by
  change (List.replicate n (some true)++some false::
    (List.replicate height (some true)++some false::List.replicate rank (some true))).length = _
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem rankPairInputLength (height : ℕ) (input : ℕ × ℕ × ℕ) :
    (encodeSteinerUnaryForestRankPair height input).length =
      (encodeSteinerUnaryForestVertexInput height input.1 input.2.1).length+
        (encodeSteinerUnaryForestVertexInput height input.1 input.2.2).length+1 := by
  simp only [encodeSteinerUnaryForestRankPair,List.length_append,List.length_cons,List.length_map]
  omega

private theorem rankPairAnswerLength (height : ℕ) (input : ℕ × ℕ × ℕ) :
    (steinerUnaryForestRankPairAnswer height input).length =
      (steinerUnaryForestVertexAnswer height input.1 input.2.1).length+
        (steinerUnaryForestVertexAnswer height input.1 input.2.2).length+1 := by
  simp only [steinerUnaryForestRankPairAnswer,List.length_append,List.length_cons,List.length_map]
  omega

private theorem rankPairVertexTime_mono (height : ℕ) : Monotone (steinerUnaryForestVertexDecodeTime height) := by
  intro a b sizes
  have table := steinerUnaryHistoryTableTime_mono height sizes
  have bound : steinerUnaryForestVertexTableBound height a ≤ steinerUnaryForestVertexTableBound height b := by
    unfold steinerUnaryForestVertexTableBound
    gcongr
  have cap := Nat.add_le_add sizes bound
  have square := Nat.pow_le_pow_left cap 2
  unfold steinerUnaryForestVertexDecodeTime
  dsimp only
  omega

private theorem rankPairVertexTime_eval (height X : ℕ) :
    (steinerUnaryForestVertexDecodeMachine_polytime height).time.eval X = steinerUnaryForestVertexDecodeTime height X := by
  simp only [steinerUnaryForestVertexDecodeMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryTableTime_eval,steinerUnaryForestVertexDecodeTime,
    steinerUnaryForestVertexTableBound]

/-- Both copies of the native vertex clock and the linear transfers. -/
def steinerUnaryForestRankPairTime (height X : ℕ) : ℕ :=
  4*X+7+2*steinerUnaryForestVertexDecodeTime height X

theorem steinerUnaryForestRankPairTime_mono (height : ℕ) : Monotone (steinerUnaryForestRankPairTime height) := by
  intro a b sizes
  have decoded := rankPairVertexTime_mono height sizes
  unfold steinerUnaryForestRankPairTime
  omega

/-- The decoded pair has only the two field words and their separator. -/
theorem steinerUnaryForestRankPairAnswer_length_le (height : ℕ) (input : ℕ × ℕ × ℕ) :
    (steinerUnaryForestRankPairAnswer height input).length ≤ (encodeSteinerUnaryForestRankPair height input).length+2 := by
  rw [rankPairAnswerLength,rankPairInputLength,rankPairRawLength,rankPairRawLength]
  have left := steinerUnaryForestVertexAnswer_length_le height input.1 input.2.1
  have right := steinerUnaryForestVertexAnswer_length_le height input.1 input.2.2
  omega

/-- Two valid original ranks have a unary input polynomial in the vertex count at fixed height. -/
theorem encodeSteinerUnaryForestRankPair_index_length_le {n h : ℕ} (left right : Fin (steinerForestNetworkSize n h)) :
    (encodeSteinerUnaryForestRankPair h (n,left.val,right.val)).length ≤ 2*(n+h+6*n*(n+1)^h+2)+1 := by
  rw [rankPairInputLength]
  dsimp only [Prod.fst,Prod.snd]
  have first := encodeSteinerUnaryForestVertexInput_index_length_le left
  have second := encodeSteinerUnaryForestVertexInput_index_length_le right
  omega

/-- Decode both original rank words in one native run and return exactly their ordered records. -/
noncomputable def steinerUnaryForestRankPairMachine_run (height : ℕ) (input : ℕ × ℕ × ℕ) :
    let word := encodeSteinerUnaryForestRankPair height input
    TM2OutputsInTime steinerUnaryForestRankPairMachine word (some (steinerUnaryForestRankPairAnswer height input))
      (steinerUnaryForestRankPairTime height word.length) := by
  rcases input with ⟨n,left,right⟩
  let L := encodeSteinerUnaryForestVertexInput height n left
  let R := encodeSteinerUnaryForestVertexInput height n right
  let A := steinerUnaryForestVertexAnswer height n left
  let B := steinerUnaryForestVertexAnswer height n right
  let S := RankPairSymbol
  let X := (encodeSteinerUnaryForestRankPair height (n,left,right)).length
  have size : X = L.length+R.length+1 := rankPairInputLength height (n,left,right)
  have prep := rankPairPrepare L R
  have first := rankPairDecodeLeft height n left (R.map Sum.inr)
  have save := rankPairArchiveRun (R.map Sum.inr) (A.map Sum.inr)
  have second := rankPairDecodeRight height n right (rankPairBoundary::(A.map Sum.inr).reverse)
  have finish := rankPairEmitRun (A.map (Sum.inr : Option Bool → S)) (B.map Sum.inr)
  rw [List.length_map] at save finish
  have run := rankPairThen (rankPairThen (rankPairThen (rankPairThen prep first) save) second) finish
  have leftClock := rankPairVertexTime_mono height (show L.length ≤ X by omega)
  have rightClock := rankPairVertexTime_mono height (show R.length ≤ X by omega)
  have leftSize : A.length ≤ left+3 := steinerUnaryForestVertexAnswer_length_le height n left
  have rawSize : L.length = n+height+left+2 := rankPairRawLength height n left
  change RankPairRun (initList _ _) (haltList _ _) _
  rw [rankPairInit,rankPairDone]
  apply rankPairWithin run
  change 2*L.length+2+steinerUnaryForestVertexDecodeTime height L.length+(A.length+1)+
    steinerUnaryForestVertexDecodeTime height R.length+(A.length+2) ≤ steinerUnaryForestRankPairTime height X
  unfold steinerUnaryForestRankPairTime
  omega

/-- Valid ranked output is the input frame of the native decoded-arc selector. -/
theorem steinerUnaryForestRankPairAnswer_index {n h : ℕ} (left right : Fin (steinerForestNetworkSize n h)) :
    steinerUnaryForestRankPairAnswer h (n,left.val,right.val) =
      encodeSteinerUnaryForestArcHeader (steinerForestRankFields n h left.val,steinerForestRankFields n h right.val) := by
  simp only [steinerUnaryForestRankPairAnswer,encodeSteinerUnaryForestArcHeader,
    steinerUnaryForestVertexAnswer_index,steinerForestRankFields_decode]
  rfl

/-- A native decoder for every pair of canonical forest indices. -/
noncomputable def steinerUnaryForestRankPairMachine_run_index {n h : ℕ}
    (left right : Fin (steinerForestNetworkSize n h)) :
    let word := encodeSteinerUnaryForestRankPair h (n,left.val,right.val)
    TM2OutputsInTime steinerUnaryForestRankPairMachine word
      (some (encodeSteinerUnaryForestArcHeader (steinerForestRankFields n h left.val,steinerForestRankFields n h right.val)))
      (steinerUnaryForestRankPairTime h word.length) := by
  rw [← steinerUnaryForestRankPairAnswer_index left right]
  exact steinerUnaryForestRankPairMachine_run h (n,left.val,right.val)

/-- The pair computation has a uniform native polynomial at fixed forest height. -/
noncomputable def steinerUnaryForestRankPairMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryForestRankPair height) id (steinerUnaryForestRankPairAnswer height) where
  tm := steinerUnaryForestRankPairMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 4*Polynomial.X+Polynomial.C 7+
    Polynomial.C 2*(steinerUnaryForestVertexDecodeMachine_polytime height).time
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,rankPairVertexTime_eval,steinerUnaryForestRankPairTime]
      using steinerUnaryForestRankPairMachine_run height input

theorem steinerUnaryForestRankPairTime_eval (height X : ℕ) :
    (steinerUnaryForestRankPairMachine_polytime height).time.eval X = steinerUnaryForestRankPairTime height X := by
  simp only [steinerUnaryForestRankPairMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,rankPairVertexTime_eval,steinerUnaryForestRankPairTime]

end OnlineReachabilityPreservers
