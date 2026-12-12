import DirectedFlowCutGap.BoundedWeightedCutDraw
import DirectedFlowCutGap.RationalUpperFactorCertificate

/-! A bounded fair-bit draw from a supplied rational upper-factor law. -/
namespace DirectedFlowCutGap.RationalUpperFactorDraw

open scoped BigOperators NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open CompactExactCutLaw (Edge rationalWeight rationalWeight_eq)
open FiniteAmplification (probability)
open BoundedBitRejection (Tape)
open RawNonnegativeRational (Code)

private def nonnegativePart (q : ℚ) : ℚ≥0 := ⟨max q 0,le_max_right _ _⟩

def data {n s : ℕ} (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ) :
    List (Finset (Edge n) × Code) :=
  List.ofFn fun i => (cut i,Code.ofNNRat (nonnegativePart (mass i)))

private theorem data_value {n s : ℕ} (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (nonnegative : ∀ i, 0 ≤ mass i) (event : Finset (Edge n) → Bool) :
    RawWeightedMasses.selectedValue (data cut mass) event =
      ∑ i, if event (cut i) then (mass i : ℝ) else 0 := by
  unfold RawWeightedMasses.selectedValue
  simp only [data,List.map_ofFn,List.sum_ofFn,Function.comp_def,Code.value_ofNNRat]
  apply Finset.sum_congr rfl
  intro i _
  have value : (nonnegativePart (mass i) : ℝ) = (mass i : ℝ) := by
    change ((max (mass i) 0 : ℚ) : ℝ) = _
    rw [max_eq_left (nonnegative i)]
  rw [value]

theorem tickets_positive {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true) :
    0 < BoundedWeightedCutDraw.tickets (data cut mass) := by
  obtain ⟨_,_,nonnegative,normalized,_⟩ := of_decide_eq_true accepted
  apply RawWeightedMasses.encode_total_positive
  have normReal : (∑ i, (mass i : ℝ)) = 1 := by exact_mod_cast normalized
  rw [data_value _ _ nonnegative]
  simp [normReal]

theorem accepted_bits_le {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor T B : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true)
    (bounded : ∀ entry ∈ data cut mass, entry.2.Bounded B)
    (tape : Tape (BoundedWeightedCutDraw.tickets (data cut mass)) T) :
    (BoundedBitRejection.run (BoundedWeightedCutDraw.tickets (data cut mass)) T tape).bits ≤ (s*B+1)*T := by
  obtain ⟨_,_,nonnegative,normalized,_⟩ := of_decide_eq_true accepted
  have normReal : (∑ i, (mass i : ℝ)) = 1 := by exact_mod_cast normalized
  have probabilityOne : RawWeightedMasses.selectedValue (data cut mass) (fun _ => true) = 1 := by
    rw [data_value _ _ nonnegative]
    simp [normReal]
  have budget := BoundedWeightedCutDraw.bits_le_normalized (data cut mass) T B tape probabilityOne bounded
  simpa only [data,List.length_ofFn] using budget

def draw {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor T : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (tape : Tape (BoundedWeightedCutDraw.tickets (data cut mass)) T) : Option (Finset (Edge n)) :=
  if RationalUpperFactorCertificate.check A w factor cut mass then
    BoundedWeightedCutDraw.draw (data cut mass) T tape
  else none

theorem draw_valid {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor T : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (tape : Tape (BoundedWeightedCutDraw.tickets (data cut mass)) T) {C : Finset (Edge n)}
    (found : draw A w factor T cut mass tape = some C) :
    C ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) C (edgeThresholdDemands (graph A) (weights w)) := by
  unfold draw at found
  split at found
  · rename_i accepted
    have selected := BoundedWeightedCutDraw.draw_supported _ _ tape found
    have index : ∃ i, cut i = C := by
      simpa only [data,List.map_ofFn,Function.comp_def,List.mem_ofFn] using selected
    obtain ⟨i,rfl⟩ := index
    obtain ⟨_,feasible,_,_,_⟩ := of_decide_eq_true accepted
    have good := (RationalExactEdgeOracle.checkDemandCut_original_iff A w (cut i)).mp (feasible i)
    exact ⟨good.1,fun u v wanted =>
      good.2 u v ((RationalEdgeThresholds.demands_iff A w (u,v)).mpr wanted)⟩
  · contradiction

noncomputable section

def law {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor T : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ) : PMF (Option (Finset (Edge n))) :=
  (BoundedBitRejection.tapeLaw (BoundedWeightedCutDraw.tickets (data cut mass)) T).map
    (draw A w factor T cut mass)

theorem event_probability {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor T : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true) (event : Finset (Edge n) → Bool) :
    probability (law A w factor T cut mass) (fun x => x.any event = true) =
      (1 - (BoundedBitRejection.law (BoundedWeightedCutDraw.tickets (data cut mass)) T none).toReal) *
        (∑ i, if event (cut i) then (mass i : ℝ) else 0) := by
  obtain ⟨_,_,nonnegative,normalized,_⟩ := of_decide_eq_true accepted
  have normReal : (∑ i, (mass i : ℝ)) = 1 := by exact_mod_cast normalized
  have equal : law A w factor T cut mass = BoundedWeightedCutDraw.outputLaw (data cut mass) T := by
    unfold law BoundedWeightedCutDraw.outputLaw
    congr 1
    funext tape
    simp only [draw,accepted,ite_true]
  rw [equal,BoundedWeightedCutDraw.event_probability,data_value _ _ nonnegative event,
    data_value _ _ nonnegative (fun _ => true)]
  simp [normReal]

theorem success_probability {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor T : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true) :
    probability (law A w factor T cut mass) (fun x => x.isSome = true) =
      1 - (BoundedBitRejection.law (BoundedWeightedCutDraw.tickets (data cut mass)) T none).toReal := by
  obtain ⟨_,_,_,normalized,_⟩ := of_decide_eq_true accepted
  have normReal : (∑ i, (mass i : ℝ)) = 1 := by exact_mod_cast normalized
  have event : ∀ x : Option (Finset (Edge n)), x.any (fun _ => true) = x.isSome := by intro x; cases x <;> rfl
  simpa only [event,ite_true,normReal,mul_one] using
    event_probability A w factor T cut mass accepted (fun _ => true)

theorem marginal {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor T : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true) (e : Edge n) :
    probability (law A w factor T cut mass) (fun x => x.any (fun C => decide (e ∈ C)) = true) ≤
      (factor : ℝ)*(weights w e : ℝ) := by
  obtain ⟨_,_,nonnegative,_,caps⟩ := of_decide_eq_true accepted
  rw [event_probability _ _ _ _ _ _ accepted]
  simp only [decide_eq_true_eq]
  let m : ℝ := ∑ i, if e ∈ cut i then (mass i : ℝ) else 0
  have mNonnegative : 0 ≤ m := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact_mod_cast nonnegative i
    · exact le_rfl
  have bounded : m ≤ (factor : ℝ)*(weights w e : ℝ) := by
    have real := Rat.cast_le (K := ℝ).mpr (caps e)
    simpa [m,Rat.cast_sum,apply_ite,Rat.cast_mul,rationalWeight_eq] using real
  apply le_trans _ bounded
  exact mul_le_of_le_one_left mNonnegative (sub_le_self _ ENNReal.toReal_nonneg)

end
end DirectedFlowCutGap.RationalUpperFactorDraw
