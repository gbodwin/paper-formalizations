import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPhaseMachine

/-! Replaying the same fixed-seed late phase on each revealed prefix has polynomial total work. -/

namespace OnlineReachabilityPreservers

open scoped BigOperators

private theorem thinOnlinePrefixEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y order
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _)

private theorem thinOnlinePrefixWordLength {n : ℕ} (arrivals : List (Fin n × Fin n)) (i : ℕ) :
    (encodeSteinerUnaryCutRowStream (arrivals.take i)).length≤(encodeSteinerUnaryCutRowStream arrivals).length := by
  have partition := congrArg (fun rows => (encodeSteinerUnaryCutRowStream rows).length) (List.take_append_drop i arrivals)
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append,List.length_map,
    List.length_append] at partition ⊢
  omega

/-- One polynomial covers the sum of calls using only the requests revealed so far. -/
noncomputable def steinerUnaryOriginalLateThinOnlineClock (height : ℕ) : Polynomial ℕ :=
  Polynomial.X*steinerUnaryOriginalLateThinPhaseClock height

/-- Recomputing each revealed prefix has a polynomial total transition bound. -/
theorem steinerUnaryOriginalLateThinOnlineClock_covers (height : ℕ) {n : ℕ}
    (input : List SteinerGraphSeedStartSymbol) (arrivals : List (Fin n × Fin n)) :
    let size := input.length+(encodeSteinerUnaryCutRowStream arrivals).length
    (∑ i ∈ Finset.range arrivals.length, (steinerUnaryOriginalLateThinPhaseClock height).eval
      (input.length+(encodeSteinerUnaryCutRowStream (arrivals.take (i+1))).length))≤
      (steinerUnaryOriginalLateThinOnlineClock height).eval size := by
  intro size
  let clock := steinerUnaryOriginalLateThinPhaseClock height
  have count : arrivals.length≤(encodeSteinerUnaryCutRowStream arrivals).length := by
    simpa only [encodeSteinerUnaryCutRowStream,List.length_map] using
      steinerUnaryArcRows_count_le_frame (arrivals.map steinerUnaryArcValues)
  have bound : arrivals.length≤size := by dsimp only [size]; omega
  calc
    _ ≤ ∑ _ ∈ Finset.range arrivals.length, clock.eval size :=
      Finset.sum_le_sum fun i _ =>
        thinOnlinePrefixEvalMono clock (Nat.add_le_add_left (thinOnlinePrefixWordLength arrivals (i+1)) _)
    _ = arrivals.length*clock.eval size := by simp
    _ ≤ size*clock.eval size := Nat.mul_le_mul_right _ bound
    _ = _ := by simp only [steinerUnaryOriginalLateThinOnlineClock,Polynomial.eval_mul,Polynomial.eval_X,clock]

/-- From the start of a late phase with no prior thin requests, selection reconstructs the formal thin trace. -/
theorem steinerUnaryOriginalLateThinPhase_selected {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (history : SteinerPhaseTraces (Fin n))
    (revealed : List (Fin n × Fin n)) (thinEmpty : history.thin=[])
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset height).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (adequate : steinerBitBudget graph.toFinset height≤tape.length)
    (decoded : steinerGraphSeedFieldsOfTape height graph (tape.take (steinerBitBudget graph.toFinset height))=some fields)
    (afterEarly : limit≤history.early.length) :
    let draws := fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))
    let hubs := (draws.map Prod.fst).toFinset
    steinerUnaryLateThinReplayRows height graph tape [] revealed =
      (revealed.foldl (steinerPhaseStep early limit hubs) history).thin := by
  simpa only [thinEmpty] using
    steinerUnaryLateThinReplayRows_phase height graph tape early limit history revealed adequate decoded afterEarly

end OnlineReachabilityPreservers
