import OnlineReachabilityPreservers.SteinerUnaryForestRoundingLegMachine

/-! Enumerate precisely the layer of copied tree vertices in canonical rank order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The first layer has one block of histories for each root and direction. -/
def steinerForestRoundingCopyCount (n h : ℕ) : ℕ := n*(2*heightLexBlockCount n h)

/-- At fixed height the number of copied vertices is polynomial in the original vertex count. -/
theorem steinerForestRoundingCopyCount_le (n h : ℕ) :
    steinerForestRoundingCopyCount n h ≤ 2*n*(n+1)^h := calc
  _ ≤ n*(2*(n+1)^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (heightLexBlockCount_le_pow n h))
  _ = _ := by ring

private theorem roundingCopyCount_network (n h : ℕ) :
    steinerForestRoundingCopyCount n h ≤ steinerForestNetworkSize n h := by
  change n*(2*heightLexBlockCount n h) ≤ 3*(n*(2*heightLexBlockCount n h))
  omega

/-- An original network rank is in the initial interval exactly for a copied tree vertex. -/
theorem steinerForestRoundingCopy_rank_iff {n h : ℕ} (vertex : ForestNetworkVertex (Fin n) h) :
    (steinerForestNetworkIndex n h vertex).val < steinerForestRoundingCopyCount n h ↔ (ofLex vertex).1 = 0 := by
  let body := (ofLex vertex).2
  let history := heightNodeLexIndex (Equiv.refl (Fin n)) h (heightForestHistory body)
  let side : ℕ := if heightForestSide body then 1 else 0
  let root := heightForestRoot body
  let block := heightLexBlockCount n h
  let layer := (ofLex vertex).1
  let count := steinerForestRoundingCopyCount n h
  have rank := steinerForestNetworkIndex_value vertex
  change (steinerForestNetworkIndex n h vertex).val =
    history.val+block*side+(2*block)*root.val+count*layer.val at rank
  have sideBound : side ≤ 1 := by dsimp only [side]; split <;> omega
  have low : history.val+block*side+(2*block)*root.val < count := calc
    _ < (2*block)*(root.val+1) := by
      rw [Nat.mul_succ]
      have historyBound : history.val < block := history.isLt
      have direction := Nat.mul_le_mul_left block sideBound
      rw [Nat.mul_one] at direction
      omega
    _ ≤ count := by
      change (2*block)*(root.val+1) ≤ n*(2*block)
      rw [Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ root.isLt
  change (steinerForestNetworkIndex n h vertex).val < count ↔ layer = 0
  rw [rank]
  constructor
  · intro within
    apply Fin.ext
    change layer.val = 0
    by_contra nonzero
    have positive : 1 ≤ layer.val := Nat.pos_of_ne_zero nonzero
    have tooLarge := Nat.mul_le_mul_left count positive
    rw [Nat.mul_one] at tooLarge
    omega
  · intro zero
    have number : layer.val = 0 := congrArg Fin.val zero
    rwa [number,Nat.mul_zero,Nat.add_zero]

/-- The increasing initial ranks are an exact indexing of the original copied vertices. -/
def steinerForestRoundingCopyIndex (n h : ℕ) : HeightForestVertex (Fin n) h ≃ Fin (steinerForestRoundingCopyCount n h) where
  toFun vertex := ⟨(steinerForestNetworkIndex n h (forestNetworkCopy vertex)).val,
    (steinerForestRoundingCopy_rank_iff (forestNetworkCopy vertex)).mpr rfl⟩
  invFun index := (ofLex ((steinerForestNetworkIndex n h).symm (Fin.castLE (roundingCopyCount_network n h) index))).2
  left_inv vertex := by
    have same : Fin.castLE (roundingCopyCount_network n h)
        (⟨(steinerForestNetworkIndex n h (forestNetworkCopy vertex)).val,
          (steinerForestRoundingCopy_rank_iff (forestNetworkCopy vertex)).mpr rfl⟩ : Fin (steinerForestRoundingCopyCount n h)) =
        steinerForestNetworkIndex n h (forestNetworkCopy vertex) := Fin.ext rfl
    change (ofLex ((steinerForestNetworkIndex n h).symm (Fin.castLE _ _))).2 = vertex
    rw [same,Equiv.symm_apply_apply]
    rfl
  right_inv index := by
    let network := steinerForestNetworkIndex n h
    let address := Fin.castLE (roundingCopyCount_network n h) index
    let vertex := network.symm address
    have reverse : network vertex = address := network.apply_symm_apply address
    have within : (network vertex).val < steinerForestRoundingCopyCount n h := by
      rw [reverse]
      exact index.isLt
    have zero := (steinerForestRoundingCopy_rank_iff vertex).mp within
    have copy : forestNetworkCopy (ofLex vertex).2 = vertex := by
      apply ofLex.injective
      exact Prod.ext zero.symm rfl
    apply Fin.ext
    change (network (forestNetworkCopy (ofLex vertex).2)).val = index.val
    rw [copy,reverse]
    rfl

/-- The restricted index keeps the original rank of every copied vertex. -/
theorem steinerForestRoundingCopyIndex_val {n h : ℕ} (vertex : HeightForestVertex (Fin n) h) :
    (steinerForestRoundingCopyIndex n h vertex).val =
      (steinerForestNetworkIndex n h (forestNetworkCopy vertex)).val := rfl

/-- Every original copy occurs once when scanning the initial interval. -/
def steinerForestRoundingCopies (n h : ℕ) : List (HeightForestVertex (Fin n) h) :=
  (List.finRange (steinerForestRoundingCopyCount n h)).map (steinerForestRoundingCopyIndex n h).symm

theorem steinerForestRoundingCopies_nodup (n h : ℕ) : (steinerForestRoundingCopies n h).Nodup := by
  exact (List.nodup_finRange _).map (steinerForestRoundingCopyIndex n h).symm.injective

theorem mem_steinerForestRoundingCopies {n h : ℕ} (vertex : HeightForestVertex (Fin n) h) :
    vertex ∈ steinerForestRoundingCopies n h := by
  apply List.mem_map.mpr
  exact ⟨steinerForestRoundingCopyIndex n h vertex,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩

/-- Every enumerated rank feeds the leg decoder with its original root, side and history. -/
theorem steinerForestRoundingCopy_coordinates {n h : ℕ} (trial tier : ℕ)
    (index : Fin (steinerForestRoundingCopyCount n h)) :
    let vertex := (steinerForestRoundingCopyIndex n h).symm index
    steinerUnaryForestRoundingLegAnswer h ⟨n,trial,tier,index.val⟩ =
      encodeSteinerForestSeedLegCoordinates ⟨trial,(heightForestRoot vertex).val,tier,heightForestSide vertex,
        (heightForestHistory vertex).val.map Fin.val⟩ := by
  intro vertex
  have exactIndex : steinerForestRoundingCopyIndex n h vertex = index := Equiv.apply_symm_apply _ _
  have rank := (steinerForestRoundingCopyIndex_val vertex).symm.trans (congrArg Fin.val exactIndex)
  have copy : heightCopy (heightForestRoot vertex) (heightForestSide vertex) (heightForestHistory vertex) = vertex := rfl
  rw [← rank]
  have answer := steinerUnaryForestRoundingLegAnswer_original trial tier (heightForestRoot vertex)
    (heightForestSide vertex) (heightForestHistory vertex)
  dsimp only at answer
  rwa [copy] at answer

private abbrev RoundingOrdinalSymbol := Option Bool
private abbrev roundingOrdinalTallies (count : ℕ) : List RoundingOrdinalSymbol := List.replicate count (some true)

/-- The unary count bounds the schedule, with no rows at count zero. -/
def encodeSteinerUnaryRoundingOrdinalCount (count : ℕ) : List (Option Bool) := roundingOrdinalTallies count

/-- One ordinal row ends with its own delimiter. -/
def encodeSteinerUnaryRoundingOrdinal (rank : ℕ) : List (Option Bool) := roundingOrdinalTallies rank++[none]

/-- The rows contain the ranks from zero up to the supplied bound, in increasing order. -/
def steinerUnaryRoundingOrdinals (count : ℕ) : List (Option Bool) :=
  (List.range count).flatMap encodeSteinerUnaryRoundingOrdinal

/-- Exactly the native decoder's matching indexed vertices, in the same order as the ordinal stream. -/
theorem steinerUnaryRoundingOrdinals_copies (n h : ℕ) :
    steinerUnaryRoundingOrdinals (steinerForestRoundingCopyCount n h) =
      (steinerForestRoundingCopies n h).flatMap fun vertex =>
        encodeSteinerUnaryRoundingOrdinal (steinerForestNetworkIndex n h (forestNetworkCopy vertex)).val := by
  let count := steinerForestRoundingCopyCount n h
  have values : (List.finRange count).map Fin.val = List.range count := by
    apply List.ext_getElem
    · simp
    · intro index inside _
      simp [List.getElem_range]
  rw [steinerUnaryRoundingOrdinals,← values,steinerForestRoundingCopies,List.flatMap_map,List.flatMap_map]
  congr 1
  funext index
  let ranked := steinerForestRoundingCopyIndex n h
  have exactRank : (steinerForestNetworkIndex n h (forestNetworkCopy (ranked.symm index))).val = index.val :=
    (steinerForestRoundingCopyIndex_val _).symm.trans (congrArg Fin.val (ranked.apply_symm_apply index))
  simp only [exactRank,ranked]

private inductive RoundingOrdinalLabel where
  | next | copy | restore
  deriving DecidableEq

private instance : Fintype RoundingOrdinalLabel where
  elems := {.next,.copy,.restore}
  complete label := by cases label <;> decide

private abbrev RoundingOrdinalRegister := Option RoundingOrdinalSymbol
private abbrev RoundingOrdinalProgram := StackMachineTag.Program (Fin 3) RoundingOrdinalSymbol RoundingOrdinalLabel RoundingOrdinalRegister

private def roundingOrdinalNext (label : RoundingOrdinalLabel) : RoundingOrdinalProgram := load (fun _ => none) (goto (fun _ => label))

private def roundingOrdinalProgram : RoundingOrdinalLabel → RoundingOrdinalProgram
  | .next => pop 0 (fun _ seen => seen) <| branch Option.isSome
      (push 1 (fun _ => none) (roundingOrdinalNext .copy)) (load (fun _ => none) halt)
  | .copy => pop 0 (fun _ seen => seen) <| branch Option.isSome
      (push 1 (fun _ => some true) (push 2 (fun _ => some true) (roundingOrdinalNext .copy))) (roundingOrdinalNext .restore)
  | .restore => pop 2 (fun _ seen => seen) <| branch Option.isSome
      (push 0 (fun _ => some true) (roundingOrdinalNext .restore)) (roundingOrdinalNext .next)

/-- Count down, prepending one unary row per rank so that the output is increasing. -/
abbrev steinerUnaryRoundingOrdinalMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Option Bool
  Λ := RoundingOrdinalLabel
  σ := RoundingOrdinalRegister
  m := roundingOrdinalProgram
  initialState := none
  main := .next

private abbrev RoundingOrdinalHost := steinerUnaryRoundingOrdinalMachine

private def roundingOrdinalCfg (label : Option RoundingOrdinalLabel) (count : ℕ) (out : List RoundingOrdinalSymbol) (used : ℕ) : RoundingOrdinalHost.Cfg :=
  ⟨label,none,![roundingOrdinalTallies count,out,roundingOrdinalTallies used]⟩

private abbrev RoundingOrdinalRun (a b : RoundingOrdinalHost.Cfg) (time : ℕ) :=
  EvalsToInTime RoundingOrdinalHost.step a (some b) time

private def roundingOrdinalTick {a b : RoundingOrdinalHost.Cfg} (step : RoundingOrdinalHost.step a = some b) : RoundingOrdinalRun a b 1 where
  steps := 1
  steps_le_m := le_rfl
  evals_in_steps := step

private def roundingOrdinalThen {a b c : RoundingOrdinalHost.Cfg} {x y : ℕ}
    (first : RoundingOrdinalRun a b x) (next : RoundingOrdinalRun b c y) : RoundingOrdinalRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem roundingOrdinal_copyTick (count : ℕ) (out : List RoundingOrdinalSymbol) (used : ℕ) :
    RoundingOrdinalHost.step (roundingOrdinalCfg (some .copy) (count+1) out used) =
      some (roundingOrdinalCfg (some .copy) count (some true::out) (used+1)) := by
  simp only [FinTM2.step,roundingOrdinalCfg,roundingOrdinalProgram,roundingOrdinalNext,Turing.TM2.step,Turing.TM2.stepAux]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some RoundingOrdinalLabel.copy) none)
  funext slot
  fin_cases slot <;> rfl

private theorem roundingOrdinal_copyDone (out : List RoundingOrdinalSymbol) (used : ℕ) :
    RoundingOrdinalHost.step (roundingOrdinalCfg (some .copy) 0 out used) = some (roundingOrdinalCfg (some .restore) 0 out used) := by
  simp only [FinTM2.step,roundingOrdinalCfg,roundingOrdinalProgram,roundingOrdinalNext,Turing.TM2.step,Turing.TM2.stepAux]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some RoundingOrdinalLabel.restore) none)
  funext slot
  fin_cases slot <;> rfl

private def roundingOrdinal_copy (count : ℕ) (out : List RoundingOrdinalSymbol) (used : ℕ) :
    RoundingOrdinalRun (roundingOrdinalCfg (some .copy) count out used)
      (roundingOrdinalCfg (some .restore) 0 (roundingOrdinalTallies count++out) (used+count)) (count+1) := by
  induction count generalizing out used with
  | zero => exact roundingOrdinalTick (roundingOrdinal_copyDone out used)
  | succ count ih =>
    have tick := roundingOrdinalTick (roundingOrdinal_copyTick count out used)
    have run := roundingOrdinalThen tick (ih (some true::out) (used+1))
    rw [show used+(count+1) = used+1+count by omega]
    simp only [roundingOrdinalTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem roundingOrdinal_restoreTick (count : ℕ) (out : List RoundingOrdinalSymbol) (used : ℕ) :
    RoundingOrdinalHost.step (roundingOrdinalCfg (some .restore) count out (used+1)) =
      some (roundingOrdinalCfg (some .restore) (count+1) out used) := by
  simp only [FinTM2.step,roundingOrdinalCfg,roundingOrdinalProgram,roundingOrdinalNext,Turing.TM2.step,Turing.TM2.stepAux]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some RoundingOrdinalLabel.restore) none)
  funext slot
  fin_cases slot <;> rfl

private theorem roundingOrdinal_restoreDone (count : ℕ) (out : List RoundingOrdinalSymbol) :
    RoundingOrdinalHost.step (roundingOrdinalCfg (some .restore) count out 0) = some (roundingOrdinalCfg (some .next) count out 0) := by
  simp only [FinTM2.step,roundingOrdinalCfg,roundingOrdinalProgram,roundingOrdinalNext,Turing.TM2.step,Turing.TM2.stepAux]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some RoundingOrdinalLabel.next) none)
  funext slot
  fin_cases slot <;> rfl

private def roundingOrdinal_restore (count : ℕ) (out : List RoundingOrdinalSymbol) (used : ℕ) :
    RoundingOrdinalRun (roundingOrdinalCfg (some .restore) count out used)
      (roundingOrdinalCfg (some .next) (count+used) out 0) (used+1) := by
  induction used generalizing count with
  | zero => exact roundingOrdinalTick (roundingOrdinal_restoreDone count out)
  | succ used ih =>
    have tick := roundingOrdinalTick (roundingOrdinal_restoreTick count out used)
    have run := roundingOrdinalThen tick (ih (count+1))
    rw [show count+(used+1) = count+1+used by omega]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem roundingOrdinal_nextTick (count : ℕ) (out : List RoundingOrdinalSymbol) :
    RoundingOrdinalHost.step (roundingOrdinalCfg (some .next) (count+1) out 0) =
      some (roundingOrdinalCfg (some .copy) count (none::out) 0) := by
  simp only [FinTM2.step,roundingOrdinalCfg,roundingOrdinalProgram,roundingOrdinalNext,Turing.TM2.step,Turing.TM2.stepAux]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some RoundingOrdinalLabel.copy) none)
  funext slot
  fin_cases slot <;> rfl

private theorem roundingOrdinal_nextDone (out : List RoundingOrdinalSymbol) :
    RoundingOrdinalHost.step (roundingOrdinalCfg (some .next) 0 out 0) = some (roundingOrdinalCfg none 0 out 0) := by
  simp only [FinTM2.step,roundingOrdinalCfg,roundingOrdinalProgram,roundingOrdinalNext,Turing.TM2.step,Turing.TM2.stepAux]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none none)
  funext slot
  fin_cases slot <;> rfl

private def roundingOrdinal_record (count : ℕ) (out : List RoundingOrdinalSymbol) :
    RoundingOrdinalRun (roundingOrdinalCfg (some .next) (count+1) out 0)
      (roundingOrdinalCfg (some .next) count (encodeSteinerUnaryRoundingOrdinal count++out) 0) (2*count+3) := by
  have start := roundingOrdinalTick (roundingOrdinal_nextTick count out)
  have copy := roundingOrdinal_copy count (none::out) 0
  have restore := roundingOrdinal_restore 0 (encodeSteinerUnaryRoundingOrdinal count++out) count
  rw [Nat.zero_add] at copy restore
  have shape : roundingOrdinalTallies count++none::out = encodeSteinerUnaryRoundingOrdinal count++out := by
    simp only [encodeSteinerUnaryRoundingOrdinal,List.append_assoc,List.singleton_append]
  rw [shape] at copy
  have run := roundingOrdinalThen (roundingOrdinalThen start copy) restore
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem roundingOrdinal_succ (count : ℕ) :
    steinerUnaryRoundingOrdinals (count+1) = steinerUnaryRoundingOrdinals count++encodeSteinerUnaryRoundingOrdinal count := by
  simp only [steinerUnaryRoundingOrdinals,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private def roundingOrdinal_run (count : ℕ) (out : List RoundingOrdinalSymbol) :
    RoundingOrdinalRun (roundingOrdinalCfg (some .next) count out 0)
      (roundingOrdinalCfg none 0 (steinerUnaryRoundingOrdinals count++out) 0) (count^2+2*count+1) := by
  induction count generalizing out with
  | zero => exact roundingOrdinalTick (roundingOrdinal_nextDone out)
  | succ count ih =>
    have run := roundingOrdinalThen (roundingOrdinal_record count out) (ih (encodeSteinerUnaryRoundingOrdinal count++out))
    rw [roundingOrdinal_succ,List.append_assoc]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    ring_nf
    exact Nat.le_refl _

/-- Each row is produced in exactly the unary ordinal format used by the next enumeration stages. -/
def steinerUnaryRoundingOrdinalMachine_run (count : ℕ) :
    TM2OutputsInTime steinerUnaryRoundingOrdinalMachine (encodeSteinerUnaryRoundingOrdinalCount count)
      (some (steinerUnaryRoundingOrdinals count)) (count^2+2*count+1) := by
  have run := roundingOrdinal_run count []
  rw [List.append_nil] at run
  have init : roundingOrdinalCfg (some .next) count [] 0 = initList RoundingOrdinalHost (encodeSteinerUnaryRoundingOrdinalCount count) := by
    apply congrArg (TM2.Cfg.mk (some RoundingOrdinalLabel.next) none)
    funext slot
    fin_cases slot <;> rfl
  have finish : roundingOrdinalCfg none 0 (steinerUnaryRoundingOrdinals count) 0 = haltList RoundingOrdinalHost (steinerUnaryRoundingOrdinals count) := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  rwa [init,finish] at run

/-- On the copied-vertex bound, the machine lists exactly every original copied rank. -/
def steinerUnaryRoundingOrdinalMachine_run_copies (n h : ℕ) :
    let count := steinerForestRoundingCopyCount n h
    TM2OutputsInTime steinerUnaryRoundingOrdinalMachine (encodeSteinerUnaryRoundingOrdinalCount count)
      (some ((steinerForestRoundingCopies n h).flatMap fun vertex =>
        encodeSteinerUnaryRoundingOrdinal (steinerForestNetworkIndex n h (forestNetworkCopy vertex)).val))
      (count^2+2*count+1) := by
  rw [← steinerUnaryRoundingOrdinals_copies]
  exact steinerUnaryRoundingOrdinalMachine_run _

/-- The time polynomial is measured in the length of the input count. -/
noncomputable def steinerUnaryRoundingOrdinalMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryRoundingOrdinalCount id steinerUnaryRoundingOrdinals where
  tm := steinerUnaryRoundingOrdinalMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X^2+Polynomial.C 2*Polynomial.X+Polynomial.C 1
  outputsFun count := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C_mul,Polynomial.eval_X,
      Polynomial.eval_C,encodeSteinerUnaryRoundingOrdinalCount,roundingOrdinalTallies,List.length_replicate] using steinerUnaryRoundingOrdinalMachine_run count

/-- Each row contains as many tallies as its rank, followed by one delimiter. -/
theorem steinerUnaryRoundingOrdinals_length (count : ℕ) :
    2*(steinerUnaryRoundingOrdinals count).length = count*(count+1) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [roundingOrdinal_succ,List.length_append,Nat.mul_add,ih]
    simp only [encodeSteinerUnaryRoundingOrdinal,roundingOrdinalTallies,List.length_append,List.length_replicate,List.length_singleton]
    ring

end OnlineReachabilityPreservers
