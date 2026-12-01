import DirectedFlowCutGap.BinaryRandomWordAttempt

/-! The literal bounded-rejection loop retains the work and tape state of
all reached attempts. A missing bit terminates the loop before comparison
or any further trial. -/
namespace DirectedFlowCutGap.BinaryRejectionAttempt

open BinaryArithmetic BinaryCounters
open BinaryBoundedSampler (Output advance)

structure Result (bound : Bits) where
  sample : Option (Output bound)
  rest : Bits
  used : ℕ
  steps : ℕ

def run (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) : Result bound :=
  let zero := isZero fuel
  if stopped : zero.1 = true then
    let result : Output bound := ⟨[],true,[],[],zero.2 + 8,positive⟩
    ⟨some result,tape,0,result.steps⟩
  else
    let width := sizeBits bound
    let word := BinaryRandomWordAttempt.run width.1 tape
    match word.bits with
    | none => ⟨none,word.rest,word.used,zero.2 + width.2 + word.steps + 8⟩
    | some bits =>
      let order := BinaryArithmetic.compare bits bound
      if accepted : order.less = true then
        let result : Output bound := ⟨bits,false,[true],width.1,
          zero.2 + width.2 + word.steps + order.steps + 16,
          (compare_spec bits bound).1.mp accepted⟩
        ⟨some result,word.rest,word.used,result.steps⟩
      else
        let previous := predecessor fuel
        let rest := run bound positive previous.1 word.rest
        let earlierWork := zero.2 + width.2 + word.steps + order.steps + previous.2
        match rest.sample with
        | none => ⟨none,rest.rest,word.used + rest.used,earlierWork + rest.steps + 12⟩
        | some raw =>
          let result := advance width.1 earlierWork raw
          ⟨some result,rest.rest,word.used + rest.used,result.steps⟩
termination_by value fuel
decreasing_by
  have available : 0 < value fuel := Nat.pos_of_ne_zero fun vanished =>
    stopped ((isZero_spec fuel).1.mpr vanished)
  rw [(predecessor_spec fuel).1]
  omega

theorem run_refines (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) (start : ℕ) :
    ((BinaryBoundedSampler.draw BinaryRandomWordAttempt.literalBit bound positive fuel).run (tape,start)) =
      let outcome := run bound positive fuel tape
      outcome.sample.map fun sample => (sample,(outcome.rest,start + outcome.used)) := by
  generalize number : value fuel = trials
  induction trials using Nat.strong_induction_on generalizing fuel tape start with
  | h trials earlier =>
    rw [BinaryBoundedSampler.draw,run]
    dsimp only
    by_cases stopped : (isZero fuel).1 = true
    · simp [stopped,StateT.run_pure]
    · simp only [stopped]
      let width := (sizeBits bound).1
      let word := BinaryRandomWordAttempt.run width tape
      let actual := (BinaryRandomWord.word BinaryRandomWordAttempt.literalBit width).run (tape,start)
      have wordRefines := BinaryRandomWordAttempt.run_refines width tape start
      change actual.map BinaryRandomWordAttempt.observe =
        word.bits.map (fun bits => ((bits,word.steps),(word.rest,start + word.used))) at wordRefines
      change actual.bind _ = _
      cases requested : actual with
      | none =>
        rw [requested] at wordRefines
        have missing : word.bits = none := by simpa using wordRefines.symm
        change (BinaryRandomWordAttempt.run (sizeBits bound).1 tape).bits = none at missing
        simp [missing]
      | some received =>
        obtain ⟨physical,left,reads⟩ := received
        rw [requested] at wordRefines
        cases input : word.bits with
        | none => simp [input] at wordRefines
        | some bits =>
          simp only [input,Option.map_some,BinaryRandomWordAttempt.observe,Option.some.injEq,
            Prod.mk.injEq] at wordRefines
          obtain ⟨⟨sameBits,sameFee⟩,sameTape,sameReads⟩ := wordRefines
          dsimp only [word,width] at sameFee sameTape sameReads
          simp only [Option.bind_some,sameBits,sameFee,sameTape,sameReads]
          by_cases accepts : (BinaryArithmetic.compare bits bound).less = true
          · simp only [accepts,dite_true]
            rfl
          · simp only [accepts]
            have available : 0 < value fuel := Nat.pos_of_ne_zero fun vanished =>
              stopped ((isZero_spec fuel).1.mpr vanished)
            let previous := (predecessor fuel).1
            have smaller : value previous < trials := by
              rw [← number,show value previous = value fuel - 1 from (predecessor_spec fuel).1]
              omega
            let rest := run bound positive previous word.rest
            have next := earlier (value previous) smaller previous word.rest (start + word.used) rfl
            change (BinaryBoundedSampler.draw BinaryRandomWordAttempt.literalBit bound positive previous).run
                (word.rest,start + word.used) = rest.sample.map
                (fun sample => (sample,(rest.rest,start + word.used + rest.used))) at next
            change (((BinaryBoundedSampler.draw BinaryRandomWordAttempt.literalBit bound positive previous).run
              (word.rest,start + word.used)).bind _) = _
            rw [next]
            cases rest.sample with
            | none => simp
            | some tail =>
              simp [Nat.add_assoc]
              rfl

theorem sample_steps (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits)
    {sample : Output bound} (found : (run bound positive fuel tape).sample = some sample) :
    (run bound positive fuel tape).steps = sample.steps := by
  rw [run] at found ⊢
  dsimp only
  split
  · simp_all
    exact congrArg Output.steps found
  · split
    · simp_all
    · split
      · simp_all
        exact congrArg Output.steps found
      · split <;> simp_all

theorem run_trace (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    let r := run bound positive fuel tape
    r.rest = tape.drop r.used ∧ r.used ≤ tape.length := by
  generalize hv : value fuel = trials
  induction trials using Nat.strong_induction_on generalizing fuel tape with
  | h trials earlier =>
    rw [run]
    dsimp only
    split
    · simp
    next running =>
      let width := (sizeBits bound).1
      let word := BinaryRandomWordAttempt.run width tape
      obtain ⟨readWord,leftWord⟩ := BinaryRandomWordAttempt.run_trace width tape
      have wordFits : word.used ≤ tape.length := readWord.trans_le (min_le_right _ _)
      split
      · exact ⟨leftWord,wordFits⟩
      · split
        · exact ⟨leftWord,wordFits⟩
        · have available : 0 < value fuel := Nat.pos_of_ne_zero fun vanished =>
            running ((isZero_spec fuel).1.mpr vanished)
          let previous := (predecessor fuel).1
          have decreased : value previous < trials := by
            rw [← hv,show value previous = value fuel - 1 from (predecessor_spec fuel).1]
            omega
          let rest := run bound positive previous word.rest
          obtain ⟨leftRest,restFits⟩ := earlier (value previous) decreased previous word.rest rfl
          have suffix : rest.rest = tape.drop (word.used + rest.used) := by
            calc
              _ = word.rest.drop rest.used := leftRest
              _ = (tape.drop word.used).drop rest.used := congrArg (fun bits => bits.drop rest.used) leftWord
              _ = _ := by rw [List.drop_drop]
          have length : word.rest.length = tape.length - word.used := by
            have same := congrArg List.length leftWord
            simpa only [List.length_drop] using same
          have oldFit : rest.used ≤ word.rest.length := restFits
          have sumFits : word.used + rest.used ≤ tape.length := by
            have := oldFit.trans_eq length
            omega
          split <;> exact ⟨suffix,sumFits⟩

end DirectedFlowCutGap.BinaryRejectionAttempt
