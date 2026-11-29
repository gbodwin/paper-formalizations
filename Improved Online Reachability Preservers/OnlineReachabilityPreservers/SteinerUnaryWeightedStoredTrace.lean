import OnlineReachabilityPreservers.SteinerUnaryWeightedStoredLoopMachine
import OnlineReachabilityPreservers.SteinerBinaryWeightedTraceWork

/-! Relate the stored weighted loop and chronological request model to the reference charges. -/

namespace OnlineReachabilityPreservers

private theorem storedWeightedEncodedCutsInjective {n : ℕ} (code : Fin n → List Bool) (injective : Function.Injective code) :
    Function.Injective (List.map (binaryEncodeArcs code)) := by
  apply List.map_injective_iff.mpr
  unfold binaryEncodeArcs
  apply List.map_injective_iff.mpr
  intro first second same
  exact Prod.ext (injective (congrArg Prod.fst same)) (injective (congrArg Prod.snd same))

/-- The stored loop returns the exact reference cut sets and represented final charge vector. -/
theorem steinerWeightedStoredLoopRows_refines {n labels costWidth remainderWidth powerWidth amountWidth : ℕ}
    (arcs free : List (Fin n × Fin n)) (source target : Fin n) (supply fuel : ℕ) (simple : arcs.Nodup)
    (weight charges : (Fin n × Fin n) → ℕ) (positive : ∀ e ∈ arcs.toFinset, 0 < weight e)
    (ceiling : List Bool) (supplyWord : binaryWordValue ceiling = supply) (code : Fin n → List Bool)
    (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labels)
    (rows : List (BinaryWeightedPairRow (Fin n))) (complete : ∀ e, e ∈ rows.map BinaryWeightedPairRow.arc)
    (encoded : ∀ row ∈ rows, row.Encodes arcs.toFinset weight charges code costWidth amountWidth)
    (widths : ∀ row ∈ rows, row.ChargeWidths remainderWidth powerWidth) :
    let reference := weightedCoverLoop (weightedNetworkViolation arcs.toFinset ⟨free.toFinset,source,target⟩ weight supply) fuel charges
    let out := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows
    out.1.map BinaryWeightedPairRow.arc = rows.map BinaryWeightedPairRow.arc ∧
    (∀ row ∈ out.1, row.Encodes arcs.toFinset weight reference.1 code costWidth (amountWidth+fuel*(powerWidth+fuel+1))) ∧
    (∀ row ∈ out.1, row.ChargeWidths (remainderWidth+fuel) (powerWidth+fuel)) ∧
    out.2.map List.toFinset = reference.2 := by
  have matching (row : BinaryWeightedPairRow (Fin n)) (present : row ∈ rows) := (encoded row present).1
  have same := steinerWeightedStoredLoopRows_binary arcs free ceiling source target supply fuel rows code injective bounded matching
  obtain ⟨keys,states,limits,⟨cuts,words,sets⟩,_⟩ := binaryWeightedCoverLoopWithWork_refines arcs free source target supply fuel
    simple weight charges positive ceiling supplyWord code injective labels costWidth remainderWidth powerWidth amountWidth
    bounded rows complete encoded widths
  simp only [Fintype.card_fin] at keys states limits words
  rw [same] at keys states limits words
  have exact := storedWeightedEncodedCutsInjective code injective words
  refine ⟨keys,states,limits,?_⟩
  rw [exact]
  exact sets

/-- The chronological model changes free attachments at each arrival and reuses the latest stored table. -/
def steinerWeightedStoredTraceRows {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ) :
    List (WeightedNetworkRequestRows (Fin n)) → List (BinaryWeightedPairRow (Fin n)) →
      List (BinaryWeightedPairRow (Fin n)) × List (List (Fin n × Fin n))
  | [], rows => (rows,[])
  | demand::rest, rows =>
    let first := steinerWeightedStoredLoopRows arcs demand.free ceiling demand.source demand.target supply fuel rows
    let tail := steinerWeightedStoredTraceRows arcs ceiling supply fuel rest first.1
    (tail.1,first.2++tail.2)

/-- Splitting the requests at any prefix preserves the table handoff and chronological cuts. -/
theorem steinerWeightedStoredTraceRows_append {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (earlier later : List (WeightedNetworkRequestRows (Fin n))) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let first := steinerWeightedStoredTraceRows arcs ceiling supply fuel earlier rows
    let rest := steinerWeightedStoredTraceRows arcs ceiling supply fuel later first.1
    steinerWeightedStoredTraceRows arcs ceiling supply fuel (earlier++later) rows = (rest.1,first.2++rest.2) := by
  induction earlier generalizing rows with
  | nil => rfl
  | cons request earlier ih =>
    simp only [List.cons_append,steinerWeightedStoredTraceRows]
    rw [ih]
    simp only [List.append_assoc]

/-- Each chronological final table is the fold of the cuts, with at most the total supplied budget. -/
theorem steinerWeightedStoredTraceRows_table {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let out := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests rows
    out.1 = out.2.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows ∧
    out.2.length ≤ requests.length*fuel := by
  induction requests generalizing rows with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons request requests ih =>
    let first := steinerWeightedStoredLoopRows arcs request.free ceiling request.source request.target supply fuel rows
    let rest := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests first.1
    have table : first.1 = first.2.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows :=
      steinerWeightedStoredLoopRows_table arcs request.free ceiling request.source request.target supply fuel rows
    have budget : first.2.length ≤ fuel := steinerWeightedStoredLoopRows_count arcs request.free ceiling request.source request.target supply fuel rows
    obtain ⟨last,spent⟩ := ih first.1
    refine ⟨?_,?_⟩
    · change rest.1 = (first.2++rest.2).foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows
      rw [List.foldl_append,← table]
      exact last
    · change (first.2++rest.2).length ≤ (requests.length+1)*fuel
      rw [List.length_append,Nat.succ_mul]
      change rest.2.length ≤ requests.length*fuel at spent
      omega

private theorem storedWeightedLoopLabels {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply fuel : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) (code : Fin n → List Bool)
    (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    ∀ row ∈ (steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows).1,
      row.labels = (code row.arc.1,code row.arc.2) := by
  induction fuel generalizing rows with
  | zero => exact matching
  | succ fuel ih =>
    unfold steinerWeightedStoredLoopRows
    cases steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
    | none => exact matching
    | some cut => exact ih (steinerChargeWeightedStateRows cut rows) (steinerChargeWeightedStateRows_labels cut rows code matching)

/-- The chronological stored model agrees with the exact metered table and ordered report sequence. -/
theorem steinerWeightedStoredTraceRows_binary {n labels : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (rows : List (BinaryWeightedPairRow (Fin n))) (code : Fin n → List Bool)
    (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labels)
    (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    let stored := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests rows
    (binaryWeightedNetworkTraceWithWork (binaryEncodeArcs code arcs) ceiling n supply fuel
      (requests.map (WeightedNetworkRequestRows.encode code)) rows).1 = (stored.1,stored.2.map (binaryEncodeArcs code)) := by
  induction requests generalizing rows with
  | nil => rfl
  | cons demand requests ih =>
    let first := steinerWeightedStoredLoopRows arcs demand.free ceiling demand.source demand.target supply fuel rows
    have head := steinerWeightedStoredLoopRows_binary arcs demand.free ceiling demand.source demand.target supply fuel rows code
      injective bounded matching
    have nextLabels := storedWeightedLoopLabels arcs demand.free ceiling demand.source demand.target supply fuel rows code matching
    have tail := ih first.1 nextLabels
    simp only [List.map_cons,binaryWeightedNetworkTraceWithWork,steinerWeightedStoredTraceRows,WeightedNetworkRequestRows.encode]
    rw [head]
    dsimp only
    rw [tail]
    dsimp only
    rw [appendWeightedCutsWithWork_spec]
    simp only [List.map_append]
    rfl

private theorem storedWeightedFreeLimit {n : ℕ} (requests : List (WeightedNetworkRequestRows (Fin n))) :
    ∃ limit : ℕ, ∀ demand ∈ requests, demand.free.length ≤ limit := by
  induction requests with
  | nil => exact ⟨0,fun _ present => (List.not_mem_nil present).elim⟩
  | cons demand requests ih =>
    obtain ⟨rest,short⟩ := ih
    refine ⟨max demand.free.length rest,?_⟩
    intro request present
    rcases List.mem_cons.mp present with rfl | member
    · exact le_max_left _ _
    · exact (short request member).trans (le_max_right _ _)

/-- With the reference run's scale and fuel, the chronological stored model represents its charges and cuts. -/
theorem steinerWeightedStoredTraceRows_refines {n labels costWidth remainderWidth powerWidth amountWidth : ℕ}
    (arcs : List (Fin n × Fin n)) (simple : arcs.Nodup) (weight charges : (Fin n × Fin n) → ℕ)
    (positive : ∀ e ∈ arcs.toFinset, 0 < weight e) (supply fuel : ℕ)
    (supplyExact : supply = weightedCoverScale arcs.toFinset weight) (fuelExact : fuel = weightedCoverFuel arcs.toFinset weight)
    (ceiling : List Bool) (supplyWord : binaryWordValue ceiling = supply) (code : Fin n → List Bool)
    (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labels)
    (rows : List (BinaryWeightedPairRow (Fin n))) (complete : ∀ e, e ∈ rows.map BinaryWeightedPairRow.arc)
    (encoded : ∀ row ∈ rows, row.Encodes arcs.toFinset weight charges code costWidth amountWidth)
    (widths : ∀ row ∈ rows, row.ChargeWidths remainderWidth powerWidth) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let total := requests.length*fuel
    let reference := weightedNetworkRun arcs.toFinset weight (requests.map WeightedNetworkRequestRows.reference) charges
    let out := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests rows
    out.1.map BinaryWeightedPairRow.arc = rows.map BinaryWeightedPairRow.arc ∧
    (∀ row ∈ out.1, row.Encodes arcs.toFinset weight reference.1 code costWidth (amountWidth+total*(powerWidth+total+1))) ∧
    (∀ row ∈ out.1, row.ChargeWidths (remainderWidth+total) (powerWidth+total)) ∧
    out.2.map List.toFinset = reference.2 := by
  obtain ⟨limit,short⟩ := storedWeightedFreeLimit requests
  have matching (row : BinaryWeightedPairRow (Fin n)) (present : row ∈ rows) := (encoded row present).1
  have same := steinerWeightedStoredTraceRows_binary arcs ceiling supply fuel requests rows code injective bounded matching
  obtain ⟨keys,states,limits,⟨cuts,words,sets⟩,_⟩ := binaryWeightedNetworkTraceWithWork_refines arcs simple weight charges positive
    supply fuel supplyExact fuelExact ceiling supplyWord code injective labels costWidth remainderWidth powerWidth amountWidth limit
    bounded rows complete encoded widths requests short
  simp only [Fintype.card_fin] at keys states limits words
  rw [same] at keys states limits words
  have exact := storedWeightedEncodedCutsInjective code injective words
  refine ⟨keys,states,limits,?_⟩
  rw [exact]
  exact sets

end OnlineReachabilityPreservers
