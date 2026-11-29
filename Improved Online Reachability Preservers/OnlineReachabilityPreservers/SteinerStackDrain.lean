import OnlineReachabilityPreservers.SteinerStackTagging

/-! Clear a finite tape frame and halt with a single result symbol. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A rejecting or finishing stage consumes every remaining symbol and leaves one marker. -/
structure StackTapeDrain (K A L S : Type) [DecidableEq K] where
  ports : List K
  complete : ∀ slot, slot ∈ ports
  output : K
  mark : A
  again : L
  initial : S
  record : Option A → S
  read : S → Option A
  read_record : ∀ symbol, read (record symbol) = symbol

namespace StackTapeDrain

variable {K A L S : Type} [DecidableEq K] (drain : StackTapeDrain K A L S)

private def program : List K → StackMachineTag.Program K A L S
  | [] => push drain.output (fun _ => drain.mark) (load (fun _ => drain.initial) halt)
  | slot::rest => pop slot (fun _ => drain.record) <|
    branch (fun r => (drain.read r).isSome)
      (load (fun _ => drain.initial) (goto fun _ => drain.again)) (program rest)

/-- In each transition read until the first live tape, or write the marker and halt. -/
def code : StackMachineTag.Program K A L S := drain.program drain.ports

private def firstLive (tapes : K → List A) (ports : List K) : Option K :=
  ports.find? (fun slot => !(tapes slot).isEmpty)

private theorem program_eval (ports : List K) (register : S) (tapes : K → List A) :
    TM2.stepAux (drain.program ports) register tapes =
      match firstLive tapes ports with
      | none => ⟨none,drain.initial,Function.update tapes drain.output (drain.mark::tapes drain.output)⟩
      | some slot => ⟨some drain.again,drain.initial,Function.update tapes slot (tapes slot).tail⟩ := by
  induction ports generalizing register tapes with
  | nil => rfl
  | cons slot ports ih =>
    cases word : tapes slot with
    | nil =>
      have retained : Function.update tapes slot [] = tapes :=
        (congrArg (Function.update tapes slot) word.symm).trans (Function.update_eq_self ..)
      simp only [program,TM2.stepAux,word,List.head?_nil,List.tail_nil,retained,drain.read_record,
        Option.isSome_none,Bool.cond_false,firstLive,List.find?_cons,List.isEmpty_nil,Bool.not_true]
      exact ih _ _
    | cons mark rest =>
      simp only [program,TM2.stepAux,word,List.head?_cons,List.tail_cons,drain.read_record,
        Option.isSome_some,Bool.cond_true,firstLive,List.find?_cons,List.isEmpty_cons,Bool.not_false]

variable [Fintype K]

/-- The erasure clock charges one transition per unread symbol. -/
def mass (tapes : K → List A) : ℕ := ∑ slot : K, (tapes slot).length

private theorem mass_pop (tapes : K → List A) (slot : K) (live : (tapes slot).isEmpty = false) :
    mass (Function.update tapes slot (tapes slot).tail)+1 = mass tapes := by
  let next := Function.update tapes slot (tapes slot).tail
  have after := Finset.sum_erase_add Finset.univ (fun i => (next i).length) (Finset.mem_univ slot)
  have before := Finset.sum_erase_add Finset.univ (fun i => (tapes i).length) (Finset.mem_univ slot)
  have other : ∑ i ∈ Finset.univ.erase slot, (next i).length =
      ∑ i ∈ Finset.univ.erase slot, (tapes i).length := by
    refine Finset.sum_congr rfl ?_
    intro i member
    rw [show next i = tapes i from Function.update_of_ne (Finset.ne_of_mem_erase member) _ _]
  have less : (tapes slot).tail.length+1 = (tapes slot).length := by
    cases word : tapes slot with
    | nil => simp [word] at live
    | cons _ _ => rfl
  have own : next slot = (tapes slot).tail := Function.update_self ..
  change (∑ i : K, (next i).length)+1 = ∑ i : K, (tapes i).length
  rw [← after,← before,other,own]
  omega

/-- The entire frame is empty except for the marker at the output port. -/
noncomputable def run {host : L → StackMachineTag.Program K A L S}
    (on : host drain.again = drain.code) (tapes : K → List A) :
    EvalsToInTime (TM2.step host) ⟨some drain.again,drain.initial,tapes⟩
      (some ⟨none,drain.initial,Function.update (fun _ => []) drain.output [drain.mark]⟩) (mass tapes+1) := by
  have step : TM2.step host ⟨some drain.again,drain.initial,tapes⟩ =
      some (match firstLive tapes drain.ports with
        | none => ⟨none,drain.initial,Function.update tapes drain.output (drain.mark::tapes drain.output)⟩
        | some slot => ⟨some drain.again,drain.initial,Function.update tapes slot (tapes slot).tail⟩) := by
    change some (TM2.stepAux (host drain.again) drain.initial tapes) = _
    rw [on,code,drain.program_eval]
  cases next : firstLive tapes drain.ports with
  | none =>
    have empty : tapes = fun _ => [] := by
      funext slot
      have nowhere := List.find?_eq_none.mp next slot (drain.complete slot)
      simpa using nowhere
    rw [next,empty] at step
    rw [empty]
    exact ⟨⟨1,step⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
  | some slot =>
    let later := Function.update tapes slot (tapes slot).tail
    have live : (tapes slot).isEmpty = false := by
      have present := List.find?_some next
      cases shape : (tapes slot).isEmpty <;> simp_all
    have delta : mass later+1 = mass tapes := mass_pop tapes slot live
    rw [next] at step
    have one : EvalsToInTime (TM2.step host) ⟨some drain.again,drain.initial,tapes⟩
        (some ⟨some drain.again,drain.initial,later⟩) 1 := ⟨⟨1,step⟩,le_rfl⟩
    have rest := run on later
    have all := EvalsToInTime.trans _ _ _ _ _ _ one rest
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩
termination_by mass tapes
decreasing_by exact Nat.lt_of_succ_le delta.le

end StackTapeDrain

end OnlineReachabilityPreservers
