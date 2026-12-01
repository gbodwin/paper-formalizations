import DirectedFlowCutGap.BinarySamplerCost

/-! A literal random word keeps its tape state and charged prefix even when
it reaches the first missing bit. Successful observations agree with the
binary-counter word routine. -/
namespace DirectedFlowCutGap.BinaryRandomWordAttempt

open BinaryArithmetic
open BinaryRandomWord (instructionBound)

structure Result where
  bits : Option Bits
  rest : Bits
  used : ℕ
  steps : ℕ

def run (count tape : Bits) : Result :=
  let zero := isZero count
  if zero.1 then ⟨some [],tape,0,zero.2 + 4⟩
  else
    let previous := predecessor count
    match tape with
    | [] => ⟨none,[],0,zero.2 + previous.2 + 12⟩
    | bit::tail =>
      let next := run previous.1 tail
      ⟨next.bits.map (List.cons bit),next.rest,next.used + 1,zero.2 + previous.2 + next.steps + 12⟩
termination_by tape.length

def literalBit : StateT (Bits × ℕ) Option Bool := fun (tape,used) =>
  match tape with
  | [] => none
  | bit::tail => some (bit,(tail,used + 1))

def observe {count : Bits} (output : BinaryRandomWord.Output count × (Bits × ℕ)) :
    (Bits × ℕ) × (Bits × ℕ) :=
  ((output.1.bits,output.1.steps),output.2)

theorem run_refines (count tape : Bits) (start : ℕ) :
    ((BinaryRandomWord.word literalBit count).run (tape,start)).map observe =
      let r := run count tape
      r.bits.map fun result => ((result,r.steps),(r.rest,start + r.used)) := by
  induction tape generalizing count start with
  | nil =>
    rw [BinaryRandomWord.word,run]
    dsimp only
    by_cases zero : (isZero count).1 = true
    · simp [zero,observe,StateT.run_pure]
    · have drained : literalBit.run ([],start) = none := rfl
      simp [zero,StateT.run_bind,drained]
  | cons bit tail ih =>
    rw [BinaryRandomWord.word,run]
    dsimp only
    by_cases zero : (isZero count).1 = true
    · simp [zero,observe,StateT.run_pure]
    · let previous := (predecessor count).1
      have smaller := ih previous (start + 1)
      have countOrder (k : ℕ) : start + 1 + k = start + (k + 1) := by omega
      simp only [zero] at ⊢
      change (((BinaryRandomWord.word literalBit previous).run (tail,start + 1)).bind _).map _ = _
      cases reached : (BinaryRandomWord.word literalBit previous).run (tail,start + 1) with
      | none =>
        have missing : (run previous tail).bits = none := by
          rw [reached] at smaller
          simpa using smaller.symm
        simp [previous] at missing
        simp [missing]
      | some reachedWord =>
        obtain ⟨word,left,reads⟩ := reachedWord
        rw [reached] at smaller
        cases known : (run previous tail).bits with
        | none => simp [known] at smaller
        | some bits =>
          simp only [known,Option.map_some,observe,Option.some.injEq,Prod.mk.injEq] at smaller
          obtain ⟨⟨exactBits,exactFee⟩,exactRest,exactReads⟩ := smaller
          simp only [previous] at exactBits exactFee exactRest exactReads known
          simp [observe,exactBits,exactFee,exactRest,exactReads,countOrder]
          exact ⟨_,rfl,rfl,rfl⟩

theorem run_bits_length (count tape bits : Bits) (found : (run count tape).bits = some bits) :
    bits.length = value count := by
  have replay := run_refines count tape 0
  dsimp only at replay
  rw [found] at replay
  cases played : (BinaryRandomWord.word literalBit count).run (tape,0) with
  | none => simp [played] at replay
  | some observed =>
    rw [played,Option.map_some,Option.map_some] at replay
    have same := congrArg (fun o : (Bits × ℕ) × (Bits × ℕ) => o.1.1) (Option.some.inj replay)
    change observed.1.bits = bits at same
    rw [← same]
    exact observed.1.length_eq

theorem run_trace (count tape : Bits) :
    let r := run count tape
    r.used = min (value count) tape.length ∧ r.rest = tape.drop r.used := by
  induction tape generalizing count with
  | nil =>
    rw [run]
    split <;> simp
  | cons bit tail ih =>
    rw [run]
    dsimp only
    split
    next zero =>
      have size := (isZero_spec count).1.mp zero
      simp [size]
    next nonzero =>
      have size : 0 < value count := Nat.pos_of_ne_zero fun h => nonzero ((isZero_spec count).1.mpr h)
      obtain ⟨used,rest⟩ := ih (predecessor count).1
      dsimp only
      rw [List.drop_succ_cons]
      refine ⟨?_,rest⟩
      rw [used,(predecessor_spec count).1,List.length_cons]
      omega

theorem run_paid (count tape : Bits) : (run count tape).steps ≤ instructionBound count := by
  induction tape generalizing count with
  | nil =>
    have baseline := (isZero_spec count).2
    have previous := (predecessor_spec count).2.2
    rw [run]
    dsimp only
    split <;> dsimp only <;> unfold instructionBound <;> nlinarith
  | cons bit tail ih =>
    have baseline := (isZero_spec count).2
    rw [run]
    dsimp only
    split
    next zero =>
      dsimp only
      unfold instructionBound
      nlinarith
    next nonzero =>
      have size : 0 < value count := Nat.pos_of_ne_zero fun h => nonzero ((isZero_spec count).1.mpr h)
      have previous := predecessor_spec count
      have previousWidth := BinarySamplerCost.predecessor_length count
      have tailPaid : (run (predecessor count).1 tail).steps ≤ 64 * value count * (count.length + 1) := by
        apply (ih (predecessor count).1).trans
        unfold instructionBound
        rw [previous.1]
        have numeric : value count - 1 + 1 = value count := by omega
        rw [numeric]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right previousWidth 1)
      dsimp only
      unfold instructionBound
      nlinarith [previous.2.2]

end DirectedFlowCutGap.BinaryRandomWordAttempt
