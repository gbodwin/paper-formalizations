import OnlineReachabilityPreservers.SteinerUnaryGraphSeedBudgetMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixOnline

/-! Relate the native prefix runtime to the original graph, tape, and number of reveals. -/

namespace OnlineReachabilityPreservers

private abbrev PrefixSizeRows (n : ℕ) := List (Fin n × Fin n)

private theorem prefixSizeRows_le {n : ℕ} (rows : PrefixSizeRows n) :
    (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).length≤2*n*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have a := row.1.isLt
    have b := row.2.isLt
    simp only [List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.length_cons,List.length_append,
      List.length_replicate,Nat.mul_succ]
    omega

private theorem prefixSizeArrivalRows {n : ℕ} (revealed : PrefixSizeRows n) :
    (revealed.flatMap steinerForestOriginalRoundArrivalWord).length=
      (encodeSteinerUnaryArcRows (revealed.map steinerUnaryArcValues)).length := by
  induction revealed with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.flatMap_cons,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.length_cons,
      List.length_append,List.length_replicate,steinerForestOriginalRoundArrivalWord_length,ih]
    omega

/-- The raw graph count and three boundaries add fixed overhead to the unary endpoint fields and finite bits. -/
theorem steinerUnaryOriginalPrefixInput_length_le {n : ℕ} (graph revealed : PrefixSizeRows n)
    (tape : List Bool) :
    (encodeSteinerForestOriginalReplayContextSetup graph tape revealed).length≤
      n+3+tape.length+2*n*(graph.length+revealed.length) := by
  have edges := prefixSizeRows_le graph
  have arrivals := prefixSizeRows_le revealed
  simp only [encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,
    encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.length_append,List.length_map,List.length_cons,List.length_replicate,prefixSizeArrivalRows,Nat.mul_add]
  omega

private theorem prefixSizeQuadratic {n : ℕ} (graph revealed : PrefixSizeRows n) (tape : List Bool) :
    let size := n+graph.length+revealed.length+tape.length+3
    (encodeSteinerForestOriginalReplayContextSetup graph tape revealed).length≤3*size^2 := by
  intro size
  have nLe : n≤size := by dsimp only [size]; omega
  have rowsLe : graph.length+revealed.length≤size := by dsimp only [size]; omega
  have headerLe : n+3+tape.length≤size := by dsimp only [size]; omega
  have positive : 1≤size := by dsimp only [size]; omega
  have counts : 2*n*(graph.length+revealed.length)≤(2*size)*size :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 nLe) rowsLe
  have pad : size≤size*size := by simpa only [one_mul] using Nat.mul_le_mul_right size positive
  calc
    _ ≤ n+3+tape.length+2*n*(graph.length+revealed.length) :=
      steinerUnaryOriginalPrefixInput_length_le graph revealed tape
    _ ≤ size+(2*size)*size := Nat.add_le_add headerLe counts
    _ ≤ size*size+(2*size)*size := Nat.add_le_add_right pad _
    _ = 3*size^2 := by ring

/-- One polynomial in the original input counts bounds all native prefix calls at a fixed height. -/
noncomputable def steinerUnaryOriginalPrefixRawClock (height : ℕ) : Polynomial ℕ :=
  ((Polynomial.X+Polynomial.C 1)*steinerUnaryOriginalPrefixMachineClock height).comp (Polynomial.C 3*Polynomial.X^2)

/-- The whole native replay has a polynomial transition bound in the vertex, raw arc, bit, and arrival counts. -/
theorem steinerUnaryOriginalPrefixTraceTicks_raw_polynomial {n : ℕ} (height : ℕ) (graph revealed : PrefixSizeRows n)
    (tape : List Bool) :
    let size := n+graph.length+revealed.length+tape.length+3
    steinerUnaryOriginalPrefixTraceTicks height graph revealed tape≤(steinerUnaryOriginalPrefixRawClock height).eval size := by
  intro size
  let P := (Polynomial.X+Polynomial.C 1)*steinerUnaryOriginalPrefixMachineClock height
  have mono : Monotone P.eval := by
    intro a b ab
    change P.eval a≤P.eval b
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _)
  calc
    _ ≤ P.eval (encodeSteinerForestOriginalReplayContextSetup graph tape revealed).length :=
      steinerUnaryOriginalPrefixTraceTicks_polynomial height graph revealed tape
    _ ≤ P.eval (3*size^2) := mono (prefixSizeQuadratic graph revealed tape)
    _ = _ := by
      simp only [steinerUnaryOriginalPrefixRawClock,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_pow,Polynomial.eval_X,P]

/-- The original-graph machine emits one tally for each fair bit to be drawn. -/
theorem steinerUnaryGraphSeedBudgetAnswer_length (height : ℕ) {n : ℕ} (graph : PrefixSizeRows n) :
    (steinerUnaryGraphSeedBudgetAnswer height graph).length=steinerBitBudget graph.toFinset height :=
  List.length_replicate

/-- Count the original graph frame, the budget machine's transitions,
one draw per fair bit, one unit per encoded input symbol at each prefix,
and the prefix machine transitions. -/
noncomputable def steinerUnaryOriginalSampledWork {n : ℕ} (height : ℕ)
    (graph revealed : PrefixSizeRows n) (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) : ℕ :=
  let tape := List.ofFn bits
  (encodeSteinerUnaryGraphHopCodes graph).length+
    (steinerUnaryGraphSeedBudgetMachine_run height graph).steps+tape.length+
    (∑ i ∈ Finset.range (revealed.length+1),
      (encodeSteinerForestOriginalReplayContextSetup graph tape (revealed.take i)).length)+
    steinerUnaryOriginalPrefixTraceTicks height graph revealed tape

/-- Bound the sampled trace using only the original graph and arrival counts. -/
noncomputable def steinerUnaryOriginalSampledClock (height : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let graphFrame := Polynomial.C 3 * X^2
  let bits := (steinerUnaryGraphSeedBudgetValuePolynomial height).comp graphFrame
  let joined := X+bits
  graphFrame+(steinerUnaryGraphSeedBudgetMachine_polytime height).time.comp graphFrame+
    bits+(X+Polynomial.C 1)*(Polynomial.C 3*joined^2)+(steinerUnaryOriginalPrefixRawClock height).comp joined

theorem steinerUnaryOriginalSampledWork_polynomial {n : ℕ} (height : ℕ)
    (graph revealed : PrefixSizeRows n) (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) :
    steinerUnaryOriginalSampledWork height graph revealed bits≤
      (steinerUnaryOriginalSampledClock height).eval (n+graph.length+revealed.length+3) := by
  let size := n+graph.length+revealed.length+3
  let bitCap := steinerUnaryGraphSeedBudgetValueBound height (3*size^2)
  let tape := List.ofFn bits
  let clock := steinerUnaryOriginalPrefixRawClock height
  have graphFrame : (encodeSteinerUnaryGraphHopCodes graph).length≤3*size^2 := by
    have included : (encodeSteinerUnaryGraphHopCodes graph).length≤
        (encodeSteinerForestOriginalReplayContextSetup graph [] revealed).length := by
      simp only [encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,
        List.length_append,List.length_cons,List.length_map]
      exact Nat.le_add_right _ _
    exact included.trans (by simpa only [List.length_nil,Nat.add_zero,size] using prefixSizeQuadratic graph revealed [])
  have tapeLength : tape.length≤bitCap := by
    rw [show tape.length=steinerBitBudget graph.toFinset height from List.length_ofFn]
    exact (steinerUnaryGraphSeedBudgetValue_le height graph).trans
      (steinerUnaryGraphSeedBudgetValueBound_mono height graphFrame)
  have start : (steinerUnaryGraphSeedBudgetMachine_run height graph).steps≤
      (steinerUnaryGraphSeedBudgetMachine_polytime height).time.eval (3*size^2) := by
    rw [steinerUnaryGraphSeedBudgetTime_eval]
    exact (steinerUnaryGraphSeedBudgetMachine_run height graph).steps_le_m.trans
      (steinerUnaryGraphSeedBudgetTime_mono height graphFrame)
  have combined : n+graph.length+revealed.length+tape.length+3≤size+bitCap := by
    dsimp only [size]
    omega
  have frameSize (i : ℕ) : (encodeSteinerForestOriginalReplayContextSetup graph tape (revealed.take i)).length≤
      3*(size+bitCap)^2 := by
    have arrivals : (revealed.take i).length≤revealed.length := by simp
    have pref : n+graph.length+(revealed.take i).length+tape.length+3≤size+bitCap :=
      (by omega : n+graph.length+(revealed.take i).length+tape.length+3≤
        n+graph.length+revealed.length+tape.length+3).trans combined
    exact (prefixSizeQuadratic graph (revealed.take i) tape).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pref _))
  have framing :
      (∑ i ∈ Finset.range (revealed.length+1),
        (encodeSteinerForestOriginalReplayContextSetup graph tape (revealed.take i)).length)≤
        (size+1)*(3*(size+bitCap)^2) := calc
    _ ≤ ∑ _ ∈ Finset.range (revealed.length+1), 3*(size+bitCap)^2 :=
      Finset.sum_le_sum fun i _ => frameSize i
    _ = (revealed.length+1)*(3*(size+bitCap)^2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [size]; omega)
  have monotoneClock : Monotone clock.eval := by
    intro a b ab
    change clock.eval a≤clock.eval b
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _)
  have run : steinerUnaryOriginalPrefixTraceTicks height graph revealed tape≤clock.eval (size+bitCap) :=
    (steinerUnaryOriginalPrefixTraceTicks_raw_polynomial height graph revealed tape).trans (monotoneClock combined)
  calc
    _ ≤ 3*size^2+(steinerUnaryGraphSeedBudgetMachine_polytime height).time.eval (3*size^2)+bitCap+
        (size+1)*(3*(size+bitCap)^2)+clock.eval (size+bitCap) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add graphFrame start) tapeLength) framing) run
    _ = _ := by
      simp only [steinerUnaryOriginalSampledClock,Polynomial.eval_comp,Polynomial.eval_add,
        Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
        steinerUnaryGraphSeedBudgetValuePolynomial_eval,bitCap,clock,size]

/-- One height and one finite draw law give native prefix representations,
irrevocable purchases, the expected Theorem 21 bound, and a polynomial
charge for budget preparation, sampling, framing and replay. -/
theorem theorem21_online_steiner_native_sampled_polynomial {ε : ℝ} (epsilon : 0<ε) :
    ∃ height : ℕ, 0<height ∧ ∃ K : ℝ, 0<K ∧
      ∃ P : Polynomial ℕ,
      ∀ (n : ℕ) (graph revealed : PrefixSizeRows n) (Z : Arcs (Fin n)), Z⊆graph.toFinset →
        (∀ demand∈revealed, Reach Z demand.1 demand.2) →
        let B := steinerBitBudget graph.toFinset height
        let output := fun (bits : Fin B → Bool) (demandPrefix : PrefixSizeRows n) =>
          steinerOriginalPrefixSourceGraph height graph demandPrefix (List.ofFn bits)
        (steinerUnaryGraphSeedBudgetAnswer height graph).length=B ∧
        (∀ bits demandPrefix, demandPrefix<+:revealed →
          SteinerUnaryPrefixGraphRep n
            ((steinerUnaryOriginalPrefixMachineHalted height graph demandPrefix (List.ofFn bits)).stk 1287)
            (output bits demandPrefix) ∧
          output bits demandPrefix ⊆ graph.toFinset ∧ Preserves graph.toFinset (output bits demandPrefix) demandPrefix) ∧
        (∀ bits before after, before<+:after → after<+:revealed → output bits before⊆output bits after) ∧
        (∀ bits, steinerUnaryOriginalSampledWork height graph revealed bits≤P.eval (n+graph.length+revealed.length+3)) ∧
        (∑ bits, ((output bits revealed).card : ℝ))/(Fintype.card (Fin B → Bool) : ℝ)≤
          K*(n : ℝ)^(3/5+ε)*Z.card := by
  obtain ⟨height,heightPos,K,Kpos,bound⟩ := theorem21_online_steiner_native_sampled epsilon
  refine ⟨height,heightPos,K,Kpos,steinerUnaryOriginalSampledClock height,?_⟩
  intro n graph revealed Z subset feasible B output
  have possible {demandPrefix : PrefixSizeRows n} (seen : demandPrefix<+:revealed) :
      ∀ demand∈demandPrefix, Reach graph.toFinset demand.1 demand.2 :=
    fun demand present => reach_mono subset (feasible demand (seen.subset present))
  refine ⟨steinerUnaryGraphSeedBudgetAnswer_length height graph,?_,?_,?_,(bound n graph revealed Z subset feasible).2⟩
  · intro bits demandPrefix seen
    exact ⟨steinerUnaryOriginalPrefixMachine_output_correct height graph demandPrefix (List.ofFn bits) (possible seen),
      steinerOriginalPrefixSourceGraph_correct height graph demandPrefix (List.ofFn bits) (possible seen)⟩
  · intro bits before after prior seen
    exact steinerOriginalPrefixSourceGraph_prefix height graph (List.ofFn bits) prior (possible seen)
  · exact steinerUnaryOriginalSampledWork_polynomial height graph revealed

end OnlineReachabilityPreservers
