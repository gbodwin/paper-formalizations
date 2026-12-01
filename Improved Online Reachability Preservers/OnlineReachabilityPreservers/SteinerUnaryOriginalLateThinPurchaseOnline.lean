import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPurchases
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinOnline

/-! Use the original revealed demands to identify the exact thin purchase output on every prefix. -/

namespace OnlineReachabilityPreservers

open scoped BigOperators

private abbrev ThinPurchaseOnlineRows (n : ℕ) := List (Fin n × Fin n)
private abbrev ThinPurchaseOnlineSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

private theorem thinPurchaseCandidate_mem {n : ℕ} (height : ℕ) (graph : ThinPurchaseOnlineRows n)
    (tape : List Bool) (revealed : ThinPurchaseOnlineRows n) (demand : Fin n × Fin n) :
    demand ∈ steinerUnaryLateThinCandidates height graph tape revealed → demand ∈ revealed := by
  induction revealed with
  | nil => simp [steinerUnaryLateThinCandidates]
  | cons next later ih =>
    intro seen
    change demand ∈ steinerUnaryLateThinCandidateRows next (steinerUnaryOriginalLateDecisionAnswer height graph next tape)++
      steinerUnaryLateThinCandidates height graph tape later at seen
    rcases List.mem_append.mp seen with fromNext | fromLater
    · unfold steinerUnaryLateThinCandidateRows at fromNext
      split at fromNext
      · rw [List.mem_singleton] at fromNext
        rw [fromNext]
        exact List.mem_cons_self
      · exact (List.not_mem_nil fromNext).elim
    · exact List.mem_cons_of_mem _ (ih fromLater)

/-- The original filter preserves feasibility because each retained request came from the revealed input. -/
theorem steinerUnaryOriginalLateThinSelected_mem {n : ℕ} (height : ℕ) (graph : ThinPurchaseOnlineRows n)
    (tape : List Bool) (revealed : ThinPurchaseOnlineRows n) (demand : Fin n × Fin n)
    (seen : demand ∈ steinerUnaryLateThinReplayRows height graph tape [] revealed) : demand ∈ revealed := by
  let candidates := steinerUnaryLateThinCandidates height graph tape revealed
  change demand ∈ (insertListWithChecks candidates []).1.reverse at seen
  have exactSet := (insertListWithChecks_spec candidates [] List.nodup_nil).2.1
  have represented : demand ∈ (insertListWithChecks candidates []).1.toFinset := List.mem_toFinset.mpr (List.mem_reverse.mp seen)
  rw [exactSet,List.toFinset_nil,Finset.empty_union] at represented
  exact thinPurchaseCandidate_mem height graph tape revealed demand (List.mem_toFinset.mp represented)

set_option maxRecDepth 1600 in
/-- The actual output tape represents the checked Section 5 thin graph of the admitted prefix. -/
theorem steinerUnaryOriginalLateThinPurchasesAnswer_graph {n : ℕ} (height : ℕ) (graph : ThinPurchaseOnlineRows n)
    (tape external : List Bool) (seed : ThinPurchaseOnlineSeed graph.toFinset height)
    (revealed : ThinPurchaseOnlineRows n) (feasible : ∀ demand ∈ revealed, Reach graph.toFinset demand.1 demand.2) :
    let G := graph.toFinset
    let admitted := steinerUnaryLateThinReplayRows height graph tape [] revealed
    let out := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed
    ∃ rows : ThinPurchaseOnlineRows n, out.stk 246=encodeSteinerUnaryThinReplyFoldArcs rows ∧
      rows.toFinset=thinRoundRun G (thinRoundingFactor n (steinerThinThreshold n)) seed.1.2.2 admitted := by
  intro G admitted out
  let rows := steinerUnaryOriginalLateThinPurchaseRows G seed.1.2.2 seed.2.1.2 admitted
  have recorded : out.stk 246=encodeSteinerUnaryThinReplyFoldArcs rows := rfl
  have served (demand : Fin n × Fin n) (seen : demand ∈ admitted) : Reach G demand.1 demand.2 :=
    feasible demand (steinerUnaryOriginalLateThinSelected_mem height graph tape revealed demand seen)
  exact ⟨rows,recorded,steinerUnaryOriginalLateThinPurchaseRows_eq G seed.1.2.2 seed.2.1.2 admitted served⟩

private theorem thinPurchaseOnlineBoundMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y ordered
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _)

private theorem thinPurchaseOnlinePrefixLength {n : ℕ} (revealed : ThinPurchaseOnlineRows n) (count : ℕ) :
    (encodeSteinerUnaryCutRowStream (revealed.take count)).length≤(encodeSteinerUnaryCutRowStream revealed).length := by
  have same := List.take_append_drop count revealed
  have rowSplit := encodeSteinerUnaryArcRows_append
    ((revealed.take count).map steinerUnaryArcValues) ((revealed.drop count).map steinerUnaryArcValues)
  rw [← List.map_append,same] at rowSplit
  simp only [encodeSteinerUnaryCutRowStream,List.length_map,rowSplit,List.length_append]
  omega

/-- Reuse the same original tape and call the purchase program on exactly each revealed prefix. -/
theorem steinerUnaryOriginalLateThinPurchasesOnlineClock {n : ℕ} (height : ℕ)
    (input : List SteinerGraphSeedStartSymbol) (revealed : ThinPurchaseOnlineRows n) :
    let size := input.length+(encodeSteinerUnaryCutRowStream revealed).length
    (∑ i ∈ Finset.range revealed.length, (steinerUnaryOriginalLateThinPurchasesClock height).eval
      (input.length+(encodeSteinerUnaryCutRowStream (revealed.take (i+1))).length))≤
      (Polynomial.X*steinerUnaryOriginalLateThinPurchasesClock height).eval size := by
  intro size
  let clock := steinerUnaryOriginalLateThinPurchasesClock height
  have count : revealed.length≤(encodeSteinerUnaryCutRowStream revealed).length := by
    simpa only [encodeSteinerUnaryCutRowStream,List.length_map] using
      steinerUnaryArcRows_count_le_frame (revealed.map steinerUnaryArcValues)
  have bound : revealed.length≤size := by dsimp only [size]; omega
  calc
    _ ≤ ∑ _ ∈ Finset.range revealed.length, clock.eval size :=
      Finset.sum_le_sum fun i _ =>
        thinPurchaseOnlineBoundMono clock (Nat.add_le_add_left (thinPurchaseOnlinePrefixLength revealed (i+1)) _)
    _ = revealed.length*clock.eval size := by simp
    _ ≤ size*clock.eval size := Nat.mul_le_mul_right _ bound
    _ = _ := by simp only [Polynomial.eval_mul,Polynomial.eval_X,clock]

end OnlineReachabilityPreservers
