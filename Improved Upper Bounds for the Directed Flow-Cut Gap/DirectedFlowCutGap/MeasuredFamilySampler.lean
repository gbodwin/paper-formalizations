import DirectedFlowCutGap.BinaryDrawExecutionRefinement
import DirectedFlowCutGap.BinaryFamilySampler
import DirectedFlowCutGap.BinaryRejectionAttemptBounds

/-! The finite family sampler returns its existing optional result. The
separate fee also accounts for reached work if the literal tape runs out. -/
namespace DirectedFlowCutGap.MeasuredFamilySampler

open BinaryArithmetic FiniteDrawTrees

private def choiceBit : FiniteDrawTrees.Tree Bool :=
  .draw 2 (by decide) (fun i => .pure (i.val == 1))

private def literalChoice (n : ℕ) (_ : 0 < n) : StateT EncodedSolverBits.Tape Option (Fin n) :=
  fun (tape,used) => match tape with
  | [] => none
  | bit::rest =>
    if binary : n = 2 then
      some (binary.symm ▸ (if bit then (1 : Fin 2) else 0),(rest,used + 1))
    else none

private theorem choiceBit_executes : execute literalChoice choiceBit = BinaryRandomWordAttempt.literalBit := by
  funext state
  obtain ⟨tape,used⟩ := state
  cases tape with
  | nil => rfl
  | cons bit rest => cases bit <;> rfl

private theorem recordedDraw (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    EncodedSolverBits.run (BinaryBoundedSampler.draw choiceBit bound positive fuel) tape =
      let actual := BinaryRejectionAttempt.run bound positive fuel tape
      actual.sample.map fun result => (result,(actual.rest,actual.used)) := by
  change (execute literalChoice (BinaryBoundedSampler.draw choiceBit bound positive fuel)).run (tape,0) = _
  rw [BinaryDrawExecutionRefinement.execute_draw,choiceBit_executes,BinaryRejectionAttempt.run_refines]
  simp only [Nat.zero_add]

def draw {A : Type} (xs : List A) (trials : ℕ) (tape : Bits) :
    Option ((Option A × ℕ) × EncodedSolverBits.Tape) × ℕ :=
  let table := xs.toArray
  let layout := BinaryFamilySampler.listCharge table.size
  if existsItem : 0 < table.size then
    let bound := BinaryNaturalView.encode table.size
    let fuel := BinaryNaturalView.encode trials
    let positive : 0 < value bound.1 := (BinaryNaturalView.encode_value table.size).symm ▸ existsItem
    let reached := BinaryRejectionAttempt.run bound.1 positive fuel.1 tape
    let recorded := bound.2 + fuel.2 + reached.steps + 8 + layout
    let output := reached.sample.map fun sample =>
      let chosen := if sample.failed then none else
        some (Fin.cast (BinaryNaturalView.encode_value table.size) (BinaryBoundedSampler.observe sample).value)
      let item := chosen.bind fun index => table[index.val]?
      ((item,bound.2 + fuel.2 + sample.steps + 8 + layout),(reached.rest,reached.used))
    (output,recorded)
  else (some ((none,layout),(tape,0)),layout)

theorem draw_eq {A : Type} (xs : List A) (trials : ℕ) (tape : Bits) :
    (draw xs trials tape).1 = EncodedSolverBits.run (BinaryFamilySampler.choose xs trials) tape := by
  unfold draw BinaryFamilySampler.choose
  dsimp only
  by_cases available : 0 < xs.toArray.size
  · rw [dite_eq_left available,dite_eq_left available,EncodedSolverBits.run_map]
    unfold BinaryFamilySampler.index
    dsimp only
    rw [EncodedSolverBits.run_map]
    change _ = ((EncodedSolverBits.run (BinaryBoundedSampler.draw choiceBit _ _ _) tape).map _).map _
    rw [recordedDraw]
    simp only [Option.map_map,Function.comp_def]
    rfl
  · rw [dite_eq_right available,dite_eq_right available]
    rfl

theorem draw_paid {A : Type} (xs : List A) (trials : ℕ) (tape : Bits) :
    (draw xs trials tape).2 ≤ BinaryFamilySampler.budget xs.length trials + BinaryFamilySampler.listCharge xs.length := by
  let table := xs.toArray
  let n := table.size
  let bound := BinaryNaturalView.encode n
  let fuel := BinaryNaturalView.encode trials
  have numeric : n = xs.length := List.size_toArray
  have size (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have stored (k : ℕ) : (BinaryNaturalView.encode k).1.length ≤ k := by
    rw [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact size k
  have encoded (k : ℕ) : (BinaryNaturalView.encode k).2 ≤ 16 * (k + 1)^2 := by
    have width := size k
    exact (BinaryNaturalView.encode_paid k).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  unfold draw
  dsimp only
  split
  next available =>
    let good : 0 < value bound.1 := (BinaryNaturalView.encode_value n).symm ▸ available
    let reached := BinaryRejectionAttempt.run bound.1 good fuel.1 tape
    have actual := BinaryRejectionAttempt.run_paid bound.1 good fuel.1 tape
    have spent : reached.steps ≤ 2048 * (trials + 1) * (2 * trials + n + 2)^2 := by
      apply actual.trans
      unfold BinarySamplerCost.instructionBound
      rw [BinaryNaturalView.encode_value]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      have left : bound.1.length ≤ n := stored n
      have right : fuel.1.length ≤ trials := stored trials
      omega
    have boundPaid : bound.2 ≤ 16 * (n + 1)^2 := encoded n
    have fuelPaid : fuel.2 ≤ 16 * (trials + 1)^2 := encoded trials
    rw [← numeric]
    change bound.2 + fuel.2 + reached.steps + 8 + BinaryFamilySampler.listCharge n ≤ _
    unfold BinaryFamilySampler.budget
    omega
  · rw [← numeric]
    exact Nat.le_add_left _ _

theorem draw_complete_fee {A : Type} (xs : List A) (trials : ℕ) (tape : Bits)
    {result : Option A} {paid : ℕ} {rest : EncodedSolverBits.Tape}
    (found : (draw xs trials tape).1 = some ((result,paid),rest)) :
    (draw xs trials tape).2 = paid := by
  let n := xs.toArray.size
  let bound := BinaryNaturalView.encode n
  let fuel := BinaryNaturalView.encode trials
  unfold draw at found ⊢
  dsimp only at found ⊢
  by_cases available : 0 < n
  · rw [dite_eq_left available] at found ⊢
    let positive : 0 < value bound.1 := (BinaryNaturalView.encode_value n).symm ▸ available
    let reached := BinaryRejectionAttempt.run bound.1 positive fuel.1 tape
    change reached.sample.map _ = some ((result,paid),rest) at found
    change bound.2 + fuel.2 + reached.steps + 8 + BinaryFamilySampler.listCharge n = paid
    cases actual : reached.sample with
    | none => simp [actual] at found
    | some sample =>
      rw [actual,Option.map_some] at found
      have same := congrArg (fun out : (Option A × ℕ) × EncodedSolverBits.Tape => out.1.2)
        (Option.some.inj found)
      change bound.2 + fuel.2 + sample.steps + 8 + BinaryFamilySampler.listCharge n = paid at same
      rw [BinaryRejectionAttempt.sample_steps bound.1 positive fuel.1 tape actual]
      exact same
  · rw [dite_eq_right available] at found ⊢
    exact congrArg (fun out : (Option A × ℕ) × EncodedSolverBits.Tape => out.1.2)
      (Option.some.inj found)

def tapeBudget (slots trialWidth tapeLength : ℕ) : ℕ :=
  16*(slots+1)^2+16*(trialWidth+1)^2+
    BinaryRejectionAttempt.tapeBudget tapeLength slots trialWidth+8+BinaryFamilySampler.listCharge slots

theorem tapeBudget_mono {slots other : ℕ} (fits : slots ≤ other) (trialWidth tapeLength : ℕ) :
    tapeBudget slots trialWidth tapeLength ≤ tapeBudget other trialWidth tapeLength := by
  unfold tapeBudget BinaryRejectionAttempt.tapeBudget BinaryFamilySampler.listCharge
  gcongr

theorem draw_paid_by_tape {A : Type} (xs : List A) (trials : ℕ) (tape : Bits) :
    (draw xs trials tape).2 ≤ tapeBudget xs.length trials.size tape.length := by
  let n := xs.toArray.size
  let bound := BinaryNaturalView.encode n
  let fuel := BinaryNaturalView.encode trials
  have numeric : n = xs.length := List.size_toArray
  have nWidth : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have boundWidth : bound.1.length ≤ n := by
    simpa only [bound,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using nWidth
  have fuelWidth : fuel.1.length = trials.size := by
    change (BinaryNaturalView.encode trials).1.length = trials.size
    rw [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  unfold draw
  dsimp only
  split
  next available =>
    let good : 0 < value bound.1 := (BinaryNaturalView.encode_value n).symm ▸ available
    have reached := BinaryRejectionAttempt.run_paid_by_tape bound.1 good fuel.1 tape
    have spent : (BinaryRejectionAttempt.run bound.1 good fuel.1 tape).steps ≤
        BinaryRejectionAttempt.tapeBudget tape.length n trials.size := by
      apply reached.trans
      rw [fuelWidth]
      unfold BinaryRejectionAttempt.tapeBudget
      gcongr
    have boundPaid : bound.2 ≤ 16*(n+1)^2 :=
      (BinaryNaturalView.encode_paid n).trans (by gcongr)
    have fuelPaid : fuel.2 ≤ 16*(trials.size+1)^2 := BinaryNaturalView.encode_paid trials
    rw [← numeric]
    change bound.2+fuel.2+(BinaryRejectionAttempt.run bound.1 good fuel.1 tape).steps+8+
      BinaryFamilySampler.listCharge n ≤ _
    unfold tapeBudget
    omega
  · rw [← numeric]
    unfold tapeBudget
    exact Nat.le_add_left _ _

def drawIndex (count trials : ℕ) (tape : Bits) :
    Option ((Option (Fin count) × ℕ) × EncodedSolverBits.Tape) × ℕ :=
  let layout := BinaryFamilySampler.listCharge count
  if existsItem : 0 < count then
    let bound := BinaryNaturalView.encode count
    let fuel := BinaryNaturalView.encode trials
    let positive : 0 < value bound.1 := (BinaryNaturalView.encode_value count).symm ▸ existsItem
    let reached := BinaryRejectionAttempt.run bound.1 positive fuel.1 tape
    let recorded := bound.2+fuel.2+reached.steps+8+layout
    let output := reached.sample.map fun sample =>
      let chosen := if sample.failed then none else
        some (Fin.cast (BinaryNaturalView.encode_value count) (BinaryBoundedSampler.observe sample).value)
      ((chosen,bound.2+fuel.2+sample.steps+8+layout),(reached.rest,reached.used))
    (output,recorded)
  else (some ((none,layout),(tape,0)),layout)

theorem draw_through_index {A : Type} (xs : List A) (trials : ℕ) (tape : Bits) :
    let result := drawIndex xs.toArray.size trials tape
    draw xs trials tape =
      (result.1.map (fun received =>
        ((received.1.1.bind (fun i => xs.toArray[i.val]?),received.1.2),received.2)),result.2) := by
  unfold draw drawIndex
  dsimp only
  split
  · simp only [Option.map_map,Function.comp_def]
  · rfl

theorem drawIndex_paid (count trials : ℕ) (tape : Bits) :
    (drawIndex count trials tape).2 ≤ tapeBudget count trials.size tape.length := by
  have same := congrArg Prod.snd (draw_through_index (List.finRange count) trials tape)
  have paid := draw_paid_by_tape (List.finRange count) trials tape
  dsimp only at same
  rw [List.size_toArray,List.length_finRange] at same
  simpa only [same,List.length_finRange] using paid

end DirectedFlowCutGap.MeasuredFamilySampler
