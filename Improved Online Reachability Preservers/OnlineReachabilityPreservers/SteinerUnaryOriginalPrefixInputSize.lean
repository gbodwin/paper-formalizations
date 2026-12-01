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

end OnlineReachabilityPreservers
