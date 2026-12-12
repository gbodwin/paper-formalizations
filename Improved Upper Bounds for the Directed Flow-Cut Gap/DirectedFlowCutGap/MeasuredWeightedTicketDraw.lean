import DirectedFlowCutGap.BinaryWeightedMasses
import DirectedFlowCutGap.BinaryRejectionAttemptBounds

/-! Draw a binary ticket and select from its stored rational mass table. -/
namespace DirectedFlowCutGap.MeasuredWeightedTicketDraw

open BinaryArithmetic BinaryCounters
open BinaryRational (Fraction)
open BinaryWeightedMasses (encode sourceMeaning)

theorem denominator_positive (xs : List (Bits × Fraction)) : 0 < value (encode xs).denominator := by
  rw [show value (encode xs).denominator = (RawWeightedMasses.encode (sourceMeaning xs)).1 from
    congrArg Prod.fst (BinaryWeightedMasses.encode_value xs)]
  exact RawWeightedMasses.encode_den_positive _

private theorem rejection_index_width (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    ∀ r ∈ (BinaryRejectionAttempt.run bound positive fuel tape).sample, r.index.length ≤ bound.length := by
  generalize recorded : value fuel = trials
  induction trials using Nat.strong_induction_on generalizing fuel tape with
  | h trials ih =>
    rw [BinaryRejectionAttempt.run]
    dsimp only
    by_cases empty : (isZero fuel).1 = true
    · simp only [empty,dite_true]
      intro r member
      obtain rfl := Option.mem_some_iff.mp member
      exact Nat.zero_le _
    · simp only [empty,Bool.false_eq_true,dite_false]
      let count := (sizeBits bound).1
      let word := BinaryRandomWordAttempt.run count tape
      cases found : word.bits with
      | none => simp
      | some bits =>
        change (BinaryRandomWordAttempt.run (sizeBits bound).1 tape).bits = some bits at found
        by_cases accept : (BinaryArithmetic.compare bits bound).less = true
        · simp only [accept,dite_true]
          intro r member
          obtain rfl := Option.mem_some_iff.mp member
          exact (BinaryRandomWordAttempt.run_bits_length _ _ _ found).le.trans
            (BinarySamplerCost.width_value_le bound)
        · simp only [accept]
          let previous := (predecessor fuel).1
          let earlier := BinaryRejectionAttempt.run bound positive previous word.rest
          have used : value previous < trials := by
            rw [show value previous = value fuel - 1 from (predecessor_spec fuel).1,recorded]
            have fuelPos := Nat.pos_of_ne_zero (fun h => empty ((isZero_spec fuel).1.mpr h))
            omega
          have smaller := ih (value previous) used previous word.rest rfl
          cases before : earlier.sample with
          | none => simp
          | some prior =>
            have fit := smaller prior (by change prior ∈ earlier.sample; rw [before]; exact rfl)
            intro r member
            obtain rfl := Option.mem_some_iff.mp member
            exact fit

structure Output where
  label : Option Bits
  rest : Bits
  used : ℕ
  steps : ℕ

def draw (xs : List (Bits × Fraction)) (fuel tape : Bits) : Output :=
  let prepared := encode xs
  let reached := BinaryRejectionAttempt.run prepared.denominator (denominator_positive xs) fuel tape
  match reached.sample with
  | none => ⟨none,reached.rest,reached.used,prepared.steps+reached.steps+8⟩
  | some trial =>
    if trial.failed then ⟨none,reached.rest,reached.used,prepared.steps+reached.steps+8⟩
    else
      let found := BinaryWeightedChoice.choose prepared.masses trial.index
      ⟨found.1,reached.rest,reached.used,prepared.steps+reached.steps+found.2+8⟩

theorem draw_selects (xs : List (Bits × Fraction)) (fuel tape : Bits) :
    (draw xs fuel tape).label.map value =
      ((BinaryRejectionAttempt.run (encode xs).denominator (denominator_positive xs) fuel tape).sample.bind
        fun trial => if trial.failed then none else
          IntegerWeightedChoice.choose (RawWeightedMasses.encode (sourceMeaning xs)).2 (value trial.index)) := by
  unfold draw
  dsimp only
  split
  · rename_i missing
    rw [missing]
    rfl
  · rename_i trial found
    rw [found]
    cases rejected : trial.failed
    · have packs :
          BinaryWeightedChoice.meaning (encode xs).masses = (RawWeightedMasses.encode (sourceMeaning xs)).2 :=
        congrArg Prod.snd (BinaryWeightedMasses.encode_value xs)
      simp only [rejected,Bool.false_eq_true,ite_false,Option.bind_some]
      rw [BinaryWeightedChoice.choose_refines,packs]
    · simp [rejected]

/-- When the input weights sum to one, each accepted ticket selects a label. -/
theorem draw_some_of_accepted (xs : List (Bits × Fraction)) (fuel tape : Bits)
    (normalized : RawWeightedMasses.selectedValue (sourceMeaning xs) (fun _ => true) = 1)
    {trial : BinaryBoundedSampler.Output (encode xs).denominator}
    (accepted : (BinaryRejectionAttempt.run (encode xs).denominator
      (denominator_positive xs) fuel tape).sample = some trial)
    (success : trial.failed = false) : ∃ label, (draw xs fuel tape).label = some label := by
  have meaning : BinaryWeightedChoice.meaning (encode xs).masses = (RawWeightedMasses.encode (sourceMeaning xs)).2 :=
    congrArg Prod.snd (BinaryWeightedMasses.encode_value xs)
  have inside : value trial.index < IntegerWeightedChoice.total (RawWeightedMasses.encode (sourceMeaning xs)).2 := by
    rw [← meaning,BinaryWeightedMasses.normalized_ticket_count xs normalized]
    exact trial.index_lt
  obtain ⟨label, mass, chosen, _, _⟩ := IntegerWeightedChoice.choose_some inside
  have observed := draw_selects xs fuel tape
  rw [accepted] at observed
  simp only [Option.bind_some,success,Bool.false_eq_true,ite_false,chosen] at observed
  cases actual : (draw xs fuel tape).label with
  | none => simp [actual] at observed
  | some bits => exact ⟨bits,rfl⟩

theorem draw_rest (xs : List (Bits × Fraction)) (fuel tape : Bits) :
    (draw xs fuel tape).rest = tape.drop (draw xs fuel tape).used := by
  have trace := (BinaryRejectionAttempt.run_trace (encode xs).denominator (denominator_positive xs) fuel tape).1
  unfold draw
  dsimp only
  split
  · exact trace
  · split <;> exact trace

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1200000 in
private theorem draw_paid_with (xs : List (Bits × Fraction)) (fuel tape : Bits) (B C readCap : ℕ)
    (bounded : ∀ x ∈ xs, x.2.num.length ≤ B ∧ x.2.den.length ≤ B)
    (labels : ∀ x ∈ xs, x.1.length ≤ C)
    (read : (BinaryRejectionAttempt.run (encode xs).denominator (denominator_positive xs) fuel tape).steps ≤ readCap) :
    let H := xs.length*B+1
    (draw xs fuel tape).steps ≤
      (xs.length+1)^2*(512*(H+1)^2+16) + readCap + xs.length*(160*(H+1)+4*C+16)+9 := by
  let H := xs.length*B+1
  let packed := encode xs
  let reached := BinaryRejectionAttempt.run packed.denominator (denominator_positive xs) fuel tape
  let selectCap := xs.length*(160*(H+1)+4*C+16)+1
  let prepareCap := (xs.length+1)^2*(512*(H+1)^2+16)
  have prepared : packed.steps ≤ prepareCap := BinaryWeightedMasses.encode_paid xs B bounded
  have packedWidth : packed.denominator.length ≤ H := (BinaryWeightedMasses.encode_width xs B bounded).1
  change reached.steps ≤ readCap at read
  have fields (x : Bits × Bits) (member : x ∈ packed.masses) : x.1.length ≤ C ∧ x.2.length ≤ H := by
    have inInput : x.1 ∈ xs.map Prod.fst := by
      rw [← BinaryWeightedMasses.encode_labels xs]
      exact List.mem_map.mpr ⟨x,member,rfl⟩
    obtain ⟨y,within,equal⟩ := List.mem_map.mp inInput
    exact ⟨equal ▸ labels y within,(BinaryWeightedMasses.encode_width xs B bounded).2 x member⟩
  have selection (r : BinaryBoundedSampler.Output packed.denominator) (member : r ∈ reached.sample) :
      (BinaryWeightedChoice.choose packed.masses r.index).2 ≤ selectCap := by
    have index := (rejection_index_width packed.denominator (denominator_positive xs) fuel tape r member).trans packedWidth
    have cost := BinaryWeightedChoice.choose_bound packed.masses r.index H C index fields
    have length : packed.masses.length = xs.length := BinaryWeightedMasses.encode_length xs
    simpa only [length] using cost
  change (draw xs fuel tape).steps ≤ prepareCap+readCap+selectCap+8
  unfold draw
  dsimp only
  split
  · change packed.steps+reached.steps+8 ≤ _
    exact Nat.add_le_add_right ((Nat.add_le_add prepared read).trans (Nat.le_add_right _ _)) 8
  · rename_i trial found
    split
    · change packed.steps+reached.steps+8 ≤ _
      exact Nat.add_le_add_right ((Nat.add_le_add prepared read).trans (Nat.le_add_right _ _)) 8
    · change packed.steps+reached.steps+(BinaryWeightedChoice.choose packed.masses trial.index).2+8 ≤ _
      have cost := selection trial (by change trial ∈ reached.sample; rw [found]; exact rfl)
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prepared read) cost) 8

theorem draw_paid (xs : List (Bits × Fraction)) (fuel tape : Bits) (B C : ℕ)
    (bounded : ∀ x ∈ xs, x.2.num.length ≤ B ∧ x.2.den.length ≤ B)
    (labels : ∀ x ∈ xs, x.1.length ≤ C) :
    let H := xs.length*B+1
    (draw xs fuel tape).steps ≤
      (xs.length+1)^2*(512*(H+1)^2+16) +
        BinaryRejectionAttempt.tapeBudget tape.length H fuel.length +
          xs.length*(160*(H+1)+4*C+16)+9 := by
  apply draw_paid_with xs fuel tape B C _ bounded labels
  apply (BinaryRejectionAttempt.run_paid_by_tape (encode xs).denominator (denominator_positive xs) fuel tape).trans
  unfold BinaryRejectionAttempt.tapeBudget
  have packedWidth := (BinaryWeightedMasses.encode_width xs B bounded).1
  gcongr

/-- Unread tape length is absent from the bound in terms of the trial budget. -/
theorem draw_paid_by_trials (xs : List (Bits × Fraction)) (fuel tape : Bits) (B C : ℕ)
    (bounded : ∀ x ∈ xs, x.2.num.length ≤ B ∧ x.2.den.length ≤ B)
    (labels : ∀ x ∈ xs, x.1.length ≤ C) :
    let H := xs.length*B+1
    (draw xs fuel tape).steps ≤
      (xs.length+1)^2*(512*(H+1)^2+16) +
        BinaryRejectionAttempt.tapeBudget (value fuel) H fuel.length +
          xs.length*(160*(H+1)+4*C+16)+9 := by
  apply draw_paid_with xs fuel tape B C _ bounded labels
  apply (BinaryRejectionAttempt.run_paid (encode xs).denominator (denominator_positive xs) fuel tape).trans
  unfold BinarySamplerCost.instructionBound BinaryRejectionAttempt.tapeBudget
  rw [Nat.mul_comm 2048 (value fuel + 1),Nat.mul_assoc]
  have packedWidth := (BinaryWeightedMasses.encode_width xs B bounded).1
  gcongr

end DirectedFlowCutGap.MeasuredWeightedTicketDraw
