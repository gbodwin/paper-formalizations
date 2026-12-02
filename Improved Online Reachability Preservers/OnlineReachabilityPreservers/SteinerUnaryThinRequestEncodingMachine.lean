import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixFields
import OnlineReachabilityPreservers.SteinerUnaryThinAdmissionMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Reuse the original arrival word in the native graph-query alphabet. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinRequestEncodingSymbol := SteinerThinAdmissionSymbol
private abbrev ThinRequestEncodingWord := List ThinRequestEncodingSymbol
private instance : Inhabited ThinRequestEncodingSymbol := ⟨Sum.inl (Sum.inl ())⟩
private instance : Fintype ThinRequestEncodingSymbol := steinerUnaryThinAdmissionMachine.Γk₀Fin

private inductive ThinRequestEncodingLabel where
  | copy | restore | emit
  deriving DecidableEq

private instance : Fintype ThinRequestEncodingLabel where
  elems := {.copy,.restore,.emit}
  complete stage := by cases stage <;> decide

private abbrev ThinRequestEncodingProgram :=
  StackMachineTag.Program (Fin 4) ThinRequestEncodingSymbol ThinRequestEncodingLabel (Option ThinRequestEncodingSymbol)

private def thinRequestEncodingCopy :
    StackWordCopy (Fin 4) ThinRequestEncodingSymbol ThinRequestEncodingLabel (Option ThinRequestEncodingSymbol) where
  source := 0
  scratch := 1
  destination := 2
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .emit
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinRequestEncodingAtom : ThinRequestEncodingSymbol → ThinRequestEncodingSymbol
  | .inl s => .inl s
  | .inr s => .inl (steinerOriginalPrefixRequestAtom s)

private def thinRequestEncodingProgram : ThinRequestEncodingLabel → ThinRequestEncodingProgram
  | .copy => thinRequestEncodingCopy.scanCode
  | .restore => thinRequestEncodingCopy.restorePart.code
  | .emit => pop 2 (fun _ symbol => symbol) <|
      branch (fun reg => reg.isSome)
        (push 3 (fun reg => thinRequestEncodingAtom (reg.getD default))
          (load (fun _ => none) (goto fun _ => .emit)))
        (load (fun _ => none) halt)

/-- Return the directed graph-query row and keep the original request word. -/
abbrev steinerUnaryThinRequestEncodingMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := ThinRequestEncodingSymbol
  Λ := ThinRequestEncodingLabel
  σ := Option ThinRequestEncodingSymbol
  main := .copy
  initialState := none
  m := thinRequestEncodingProgram

private abbrev ThinRequestEncodingHost := steinerUnaryThinRequestEncodingMachine

private def thinRequestEncodingTapes (candidate reverse suffix : ThinRequestEncodingWord) :
    Fin 4 → ThinRequestEncodingWord := ![candidate,[],reverse,suffix]

private def thinRequestEncodingCfg (stage : Option ThinRequestEncodingLabel)
    (candidate reverse suffix : ThinRequestEncodingWord) : ThinRequestEncodingHost.Cfg :=
  ⟨stage,none,thinRequestEncodingTapes candidate reverse suffix⟩

/-- The original word and any existing graph-query suffix start on separate tapes. -/
def steinerUnaryThinRequestEncodingStart (candidate suffix : List SteinerThinAdmissionSymbol) :
    ThinRequestEncodingHost.Cfg := thinRequestEncodingCfg (some .copy) candidate [] suffix

/-- Both work tapes are empty and the original candidate is still available. -/
def steinerUnaryThinRequestEncodingHalted (candidate output : List SteinerThinAdmissionSymbol) :
    ThinRequestEncodingHost.Cfg := thinRequestEncodingCfg none candidate [] output

private abbrev ThinRequestEncodingRun (first last : ThinRequestEncodingHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinRequestEncodingHost.step first (some last) ticks

private def thinRequestEncodingThen {first middle last : ThinRequestEncodingHost.Cfg} {x y : ℕ}
    (before : ThinRequestEncodingRun first middle x) (after : ThinRequestEncodingRun middle last y) :
    ThinRequestEncodingRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinRequestEncodingEmit (candidate reverse suffix : ThinRequestEncodingWord) :
    ThinRequestEncodingRun (thinRequestEncodingCfg (some .emit) candidate reverse suffix)
      (steinerUnaryThinRequestEncodingHalted candidate (reverse.reverse.map thinRequestEncodingAtom++suffix))
      (reverse.length+1) := by
  induction reverse generalizing suffix with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (thinRequestEncodingProgram .emit) none (thinRequestEncodingTapes candidate [] suffix))=_
    have empty : thinRequestEncodingTapes candidate [] suffix 2=[] := rfl
    simp only [thinRequestEncodingProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,Option.isSome_none,
      Bool.cond_false,steinerUnaryThinRequestEncodingHalted,thinRequestEncodingCfg,List.reverse_nil,List.map_nil,List.nil_append]
    congr 2
    funext p
    fin_cases p <;> rfl
  | cons first rest ih =>
    let next := thinRequestEncodingAtom first::suffix
    have one : ThinRequestEncodingRun (thinRequestEncodingCfg (some .emit) candidate (first::rest) suffix)
        (thinRequestEncodingCfg (some .emit) candidate rest next) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (TM2.stepAux (thinRequestEncodingProgram .emit) none
        (thinRequestEncodingTapes candidate (first::rest) suffix))=_
      have on : thinRequestEncodingTapes candidate (first::rest) suffix 2=first::rest := rfl
      simp only [thinRequestEncodingProgram,TM2.stepAux,on,List.head?_cons,List.tail_cons,Option.isSome_some,
        Bool.cond_true,Option.getD_some,thinRequestEncodingCfg]
      congr 2
      funext p
      fin_cases p <;> rfl
    simpa only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.add_comm 1,Nat.add_assoc,next] using thinRequestEncodingThen one (ih next)

/-- The two native copy passes precede a single translating pass. -/
noncomputable def steinerUnaryThinRequestEncodingMachine_run (candidate suffix : List SteinerThinAdmissionSymbol) :
    ThinRequestEncodingRun (steinerUnaryThinRequestEncodingStart candidate suffix)
      (steinerUnaryThinRequestEncodingHalted candidate (candidate.map thinRequestEncodingAtom++suffix))
      (3*candidate.length+3) := by
  let tapes := thinRequestEncodingTapes candidate [] suffix
  have copied := thinRequestEncodingCopy.run (host := thinRequestEncodingProgram) rfl rfl candidate tapes rfl rfl
  change ThinRequestEncodingRun (steinerUnaryThinRequestEncodingStart candidate suffix)
    ⟨some .emit,none,Function.update tapes 2 (candidate.reverse++[])⟩ _ at copied
  rw [List.append_nil] at copied
  have chart : Function.update tapes 2 candidate.reverse=thinRequestEncodingTapes candidate candidate.reverse suffix := by
    funext p
    fin_cases p <;> rfl
  rw [chart] at copied
  have combined := thinRequestEncodingThen copied (thinRequestEncodingEmit candidate candidate.reverse suffix)
  have clock : 2*candidate.length+2+(candidate.length+1)=3*candidate.length+3 := by omega
  simpa only [thinRequestEncodingCfg,List.reverse_reverse,List.length_reverse,clock] using combined

/-- The recoded words are the exact directed rows, in their original order. -/
noncomputable def steinerUnaryThinRequestEncodingRows_run {n : ℕ} (requests : List (Fin n × Fin n))
    (suffix : List SteinerThinAdmissionSymbol) :
    let input := (requests.flatMap steinerForestOriginalRoundArrivalWord).map Sum.inr
    let output := (encodeSteinerUnaryCutRowStream requests).map Sum.inl
    ThinRequestEncodingRun (steinerUnaryThinRequestEncodingStart input suffix)
      (steinerUnaryThinRequestEncodingHalted input (output++suffix)) (6*n*requests.length+3) := by
  intro input output
  have recoded : input.map thinRequestEncodingAtom=output := by
    dsimp only [input,output]
    rw [List.map_map]
    change ((requests.flatMap steinerForestOriginalRoundArrivalWord).map
      (Sum.inl ∘ steinerOriginalPrefixRequestAtom))=_
    rw [← List.map_map,steinerOriginalPrefixRequests_word]
  have row (request : Fin n × Fin n) : (steinerForestOriginalRoundArrivalWord request).length≤2*n := by
    rw [steinerForestOriginalRoundArrivalWord_length]
    have s := request.1.isLt
    have t := request.2.isLt
    omega
  have listSize (D : List (Fin n × Fin n)) :
      (D.flatMap steinerForestOriginalRoundArrivalWord).length≤2*n*D.length := by
    induction D with
    | nil => simp
    | cons d D ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add (row d) ih).trans_eq (Nat.add_comm _ _)
  have size : input.length≤2*n*requests.length := by
    simpa only [input,List.length_map] using listSize requests
  have executed := steinerUnaryThinRequestEncodingMachine_run input suffix
  rw [recoded] at executed
  have clock : 3*input.length+3≤6*n*requests.length+3 := by
    calc
      _ ≤ 3*(2*n*requests.length)+3 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 size) 3
      _ = _ := by ring
  exact ⟨executed.toEvalsTo,executed.steps_le_m.trans clock⟩

/-- The same next-arrival bytes supply novelty and reachability in linear time. -/
noncomputable def steinerUnaryThinRequestEncodingOriginal_run {n : ℕ} (demand : Fin n × Fin n)
    (suffix : List SteinerThinAdmissionSymbol) :
    let candidate := (steinerForestOriginalRoundArrivalWord demand).map Sum.inr
    let output := (steinerUnaryOriginalLateDemand demand).map Sum.inl
    ThinRequestEncodingRun (steinerUnaryThinRequestEncodingStart candidate suffix)
      (steinerUnaryThinRequestEncodingHalted candidate (output++suffix)) (6*n+3) := by
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_singleton,Nat.mul_one,
    steinerUnaryOriginalLateDemand_bare] using steinerUnaryThinRequestEncodingRows_run [demand] suffix

end OnlineReachabilityPreservers
