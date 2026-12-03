import DirectedFlowCutGap.MeasuredFamilySampler

/-! Project a selected item after the draw while preserving all tape and work
observations. -/
namespace DirectedFlowCutGap.GroupedDrawTransfer

open BinaryArithmetic (Bits value)

private def project {A B : Type} (f : A → B)
    (result : (Option A × Nat) × EncodedSolverBits.Tape) : (Option B × Nat) × EncodedSolverBits.Tape :=
  ((result.1.1.map f,result.1.2),result.2)

private def fromLookup {A : Type} (size : Nat) (lookup : Nat → Option A) (trials : Nat) (tape : Bits) :
    Option ((Option A × Nat) × EncodedSolverBits.Tape) × Nat :=
  let layout := BinaryFamilySampler.listCharge size
  if available : 0 < size then
    let bound := BinaryNaturalView.encode size
    let fuel := BinaryNaturalView.encode trials
    let positive : 0 < value bound.1 := (BinaryNaturalView.encode_value size).symm ▸ available
    let reached := BinaryRejectionAttempt.run bound.1 positive fuel.1 tape
    let recorded := bound.2+fuel.2+reached.steps+8+layout
    let output := reached.sample.map fun sample =>
      let chosen := if sample.failed then none else
        some (Fin.cast (BinaryNaturalView.encode_value size) (BinaryBoundedSampler.observe sample).value)
      ((chosen.bind (fun index => lookup index.val),bound.2+fuel.2+sample.steps+8+layout),
        (reached.rest,reached.used))
    (output,recorded)
  else (some ((none,layout),(tape,0)),layout)

private theorem draw_lookup {A : Type} (xs : List A) (trials : Nat) (tape : Bits) :
    MeasuredFamilySampler.draw xs trials tape =
      fromLookup xs.toArray.size (fun i => xs.toArray[i]?) trials tape := rfl

theorem draw_map {A B : Type} (f : A → B) (xs : List A) (trials : Nat) (tape : Bits) :
    MeasuredFamilySampler.draw (xs.map f) trials tape =
      let result := MeasuredFamilySampler.draw xs trials tape
      (result.1.map (project f),result.2) := by
  simp only [draw_lookup]
  rw [← List.map_toArray,Array.size_map]
  unfold fromLookup
  dsimp only
  split
  · simp [project,Function.comp_def]
  · rfl

theorem draw_trace {A : Type} (xs : List A) (trials : Nat) (tape : Bits)
    {selected : Option A} {fee : Nat} {rest : Bits} {used : Nat}
    (found : (MeasuredFamilySampler.draw xs trials tape).1 = some ((selected,fee),(rest,used))) :
    rest = tape.drop used ∧ used ≤ tape.length := by
  unfold MeasuredFamilySampler.draw at found
  dsimp only at found
  split at found
  · rename_i available
    let bound := BinaryNaturalView.encode xs.toArray.size
    let fuel := BinaryNaturalView.encode trials
    let positive : 0 < value bound.1 := (BinaryNaturalView.encode_value xs.toArray.size).symm ▸ available
    let ran := BinaryRejectionAttempt.run bound.1 positive fuel.1 tape
    obtain ⟨s,_,same⟩ := Option.map_eq_some_iff.mp found
    have suffix : ran.rest = rest := congrArg Prod.fst (congrArg Prod.snd same)
    have count : ran.used = used := congrArg Prod.snd (congrArg Prod.snd same)
    have observed := BinaryRejectionAttempt.run_trace bound.1 positive fuel.1 tape
    change ran.rest = tape.drop ran.used ∧ ran.used ≤ tape.length at observed
    simpa only [suffix,count] using observed
  · have same := congrArg Prod.snd (Option.some.inj found)
    have suffix : tape = rest := congrArg Prod.fst same
    have count : 0 = used := congrArg Prod.snd same
    rw [← suffix,← count]
    simp

end DirectedFlowCutGap.GroupedDrawTransfer
