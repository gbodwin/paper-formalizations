import DirectedFlowCutGap.MeasuredWeightedTicketDraw
import DirectedFlowCutGap.BinaryDrawTreeExecution
import DirectedFlowCutGap.BinaryDrawExecutionRefinement
import DirectedFlowCutGap.BoundedWeightedCutDraw
import DirectedFlowCutGap.EncodedSolverBits

/-! The recorded weighted draw has the same law as weighted ticket selection. -/
namespace DirectedFlowCutGap.MeasuredWeightedTicketDrawLaw

open BinaryArithmetic
open BinaryRational (Fraction)
open BinaryWeightedMasses (encode sourceMeaning)
open MeasuredWeightedTicketDraw (denominator_positive)
open FiniteDrawTrees

variable (xs : List (Bits × Fraction))

def selectTicket (n : ℕ) (ticket : Option (Fin n)) : Option ℕ :=
  ticket.bind fun i => IntegerWeightedChoice.choose (RawWeightedMasses.encode (sourceMeaning xs)).2 i.val

def outputValue (fuel tape : Bits) : Option ℕ :=
  (MeasuredWeightedTicketDraw.draw xs fuel tape).label.map value

private def bitTree : FiniteDrawTrees.Tree Bool := .draw 2 (by decide) (fun i => .pure (i.val == 1))

private def readBit (n : ℕ) (_ : 0 < n) : StateT EncodedSolverBits.Tape Option (Fin n) :=
  fun (bits,used) => match bits with
  | [] => none
  | b::rest => if h : n = 2 then some (h.symm ▸ (if b then (1 : Fin 2) else 0),(rest,used+1)) else none

private theorem encoded_run (bound fuel : Bits) (positive : 0 < value bound) (tape : Bits) :
    EncodedSolverBits.run (LazyFairBitTrees.rejection (value bound) positive (value fuel)) tape =
      let result := BinaryRejectionAttempt.run bound positive fuel tape
      result.sample.map fun r => (BinaryBoundedSampler.observe r,(result.rest,result.used)) := by
  have observes : map BinaryBoundedSampler.observe (BinaryBoundedSampler.draw bitTree bound positive fuel) =
      LazyFairBitTrees.rejection (value bound) positive (value fuel) :=
    BinaryDrawTreeExecution.draw_observe bound fuel positive
  rw [← observes, EncodedSolverBits.run_map]
  have agreement : execute readBit bitTree = BinaryRandomWordAttempt.literalBit := by
    funext state
    obtain ⟨bits,used⟩ := state
    cases bits with
    | nil => rfl
    | cons bit rest => cases bit <;> rfl
  change (Option.map _ ((execute readBit (BinaryBoundedSampler.draw bitTree bound positive fuel)).run (tape,0))) = _
  rw [BinaryDrawExecutionRefinement.execute_draw,agreement,BinaryRejectionAttempt.run_refines]
  simp only [Nat.zero_add,Option.map_map,Function.comp_def]

private def ticket {n : ℕ} (output : BitSamplerCoupling.DefaultOutput n) : Option (Fin n) :=
  if output.failed then none else some output.value

private theorem outcome_on_tape (fuel tape : Bits) :
    outputValue xs fuel tape =
      ((EncodedSolverBits.run (LazyFairBitTrees.rejection (value (encode xs).denominator)
        (denominator_positive xs) (value fuel)) tape).map Prod.fst).bind
          (fun r => selectTicket xs _ (ticket r)) := by
  rw [encoded_run]
  unfold outputValue
  rw [MeasuredWeightedTicketDraw.draw_selects]
  dsimp only
  rw [Option.map_map]
  cases (BinaryRejectionAttempt.run (encode xs).denominator (denominator_positive xs) fuel tape).sample with
  | none => rfl
  | some trial => cases marked : trial.failed <;> simp [marked,Function.comp_def,ticket,BinaryBoundedSampler.observe,selectTicket]

noncomputable section

private theorem ideal_tickets (n T : ℕ) (hn : 0 < n) :
    (ideal (LazyFairBitTrees.rejection n hn T)).map ticket = BoundedBitRejection.law n T := by
  rw [LazyFairBitTrees.rejection_law,PMF.map_comp,← BoundedBitRejection.run_law]
  congr 1
  funext tape
  simp only [Function.comp_def,BitSamplerCoupling.fallbackRun,ticket]
  have returns (x : Option (Fin n)) (default : Fin n) :
      (if x.isNone then none else some (x.getD default)) = x := by cases x <;> rfl
  exact returns _ ⟨0,hn⟩

theorem literal_law (fuel : Bits) (q : ℕ)
    (enough : FairBitWords.width (value (encode xs).denominator) * value fuel ≤ q) :
    (EncodedSolverBits.fairTape q).map (outputValue xs fuel) =
      (BoundedBitRejection.law (value (encode xs).denominator) (value fuel)).map
        (selectTicket xs _) := by
  let k := value (encode xs).denominator
  let p := denominator_positive xs
  let tree := LazyFairBitTrees.rejection k p (value fuel)
  have within : Within q tree := within_mono (LazyFairBitTrees.rejection_within k p (value fuel)) (by simpa only [Nat.mul_comm] using enough)
  have same := EncodedSolverBits.run_fairTape within (LazyFairBitTrees.rejection_binary k p (value fuel))
  calc
    _ = ((EncodedSolverBits.fairTape q).map
        (fun tape => (EncodedSolverBits.run tree tape).map Prod.fst)).map
          (fun result => result.bind fun r => selectTicket xs k (ticket r)) := by
      rw [PMF.map_comp]
      congr 1
      funext tape
      exact outcome_on_tape xs fuel tape
    _ = (ideal tree).map (fun r => selectTicket xs k (ticket r)) := by
      rw [same,PMF.map_comp]
      rfl
    _ = _ := by
      calc
        _ = ((ideal tree).map ticket).map (selectTicket xs k) := (PMF.map_comp ..).symm
        _ = _ := by rw [show (ideal tree).map ticket = _ from ideal_tickets k (value fuel) p]

theorem literal_normalized_law (fuel : Bits) (q : ℕ)
    (normalized : RawWeightedMasses.selectedValue (sourceMeaning xs) (fun _ => true) = 1)
    (enough : FairBitWords.width (value (encode xs).denominator) * value fuel ≤ q) :
    (EncodedSolverBits.fairTape q).map (outputValue xs fuel) =
      (BoundedBitRejection.tapeLaw (BoundedWeightedCutDraw.tickets (sourceMeaning xs)) (value fuel)).map
        (BoundedWeightedCutDraw.draw (sourceMeaning xs) (value fuel)) := by
  have masses : BinaryWeightedChoice.meaning (encode xs).masses = (RawWeightedMasses.encode (sourceMeaning xs)).2 :=
    congrArg Prod.snd (BinaryWeightedMasses.encode_value xs)
  have size : value (encode xs).denominator = BoundedWeightedCutDraw.tickets (sourceMeaning xs) := by
    rw [← BinaryWeightedMasses.normalized_ticket_count xs normalized,masses]
    rfl
  have convert (k : ℕ) (same : k = BoundedWeightedCutDraw.tickets (sourceMeaning xs)) :
      (BoundedBitRejection.law k (value fuel)).map (selectTicket xs k) =
        (BoundedBitRejection.tapeLaw (BoundedWeightedCutDraw.tickets (sourceMeaning xs)) (value fuel)).map
          (BoundedWeightedCutDraw.draw (sourceMeaning xs) (value fuel)) := by
    subst k
    rw [← BoundedBitRejection.run_law,PMF.map_comp]
    rfl
  exact (literal_law xs fuel q enough).trans (convert _ size)

end
end DirectedFlowCutGap.MeasuredWeightedTicketDrawLaw
