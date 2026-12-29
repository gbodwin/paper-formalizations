import GreedyShortcuts.ChainCoverControlWork

/-! Row and slot visits to build the two exact packed requests. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput

/-- Count the packed split layout, the sparse-index map, and the supply
array written by the first request. -/
def preparedSplitRequestWithPackingVisits (p : Prepared) (ell : ℕ) :
    Request (4*p.labels.size+2) × ℕ :=
  let k := min ell p.labels.size
  let index := compactIndex p.labels.size
  let layout := packedArcsWithPackingVisits k p.edges
  let packed := layout.1.map fun a => ⟨⟨index a.tail,index a.head,a.price⟩,a.limit⟩
  let supply := Vector.ofFn fun i =>
    if i = index .source then (k : ℤ) else if i = index .sink then -(k : ℤ) else 0
  (⟨packed,supply⟩,layout.2+2*layout.1.length+2+(4*p.labels.size+3))

theorem preparedSplitRequestWithPackingVisits_spec (p : Prepared) (ell : ℕ) :
    (preparedSplitRequestWithPackingVisits p ell).1 = preparedSplitRequest p ell ∧
    (preparedSplitRequestWithPackingVisits p ell).2 = 61*p.labels.size+6*p.edges.length+19 := by
  have h := packedArcsWithPackingVisits_spec (min ell p.labels.size) p.edges
  simp only [preparedSplitRequestWithPackingVisits,preparedSplitRequest,h.1,h.2,arcs_length,
    List.length_finRange,true_and]
  omega

/-- Count the residual layout and auxiliary artificial-source rows
needed to formulate the second request. -/
def preparedPriceRequestWithPackingVisits (p : Prepared) (ell : ℕ) (first : List ℕ) :
    Request (4*p.labels.size+2+1) × ℕ :=
  let support := residualArcsWithPackingVisits (min ell p.labels.size) p.edges first
  let packed := auxiliaryArcsWithPackingVisits support.1
  (⟨packed.1,auxiliarySupply (4*p.labels.size+2)⟩,support.2+packed.2+4*p.labels.size+4)

theorem preparedPriceRequestWithPackingVisits_spec (p : Prepared) (ell : ℕ) (first : List ℕ) :
    (preparedPriceRequestWithPackingVisits p ell first).1 = preparedPriceRequest p ell first ∧
    (preparedPriceRequestWithPackingVisits p ell first).2 ≤ 189*p.labels.size+24*p.edges.length+57 := by
  let k := min ell p.labels.size
  let support := residualArcs k p.edges first
  have h := residualArcsWithPackingVisits_spec k p.edges first
  have hRows := residualArcs_length k p.edges first
  rw [arcs_length,List.length_finRange] at hRows
  change support.length ≤ _ at hRows
  unfold preparedPriceRequestWithPackingVisits preparedPriceRequest
  simp only [← show k = min ell p.labels.size from rfl,h.1]
  change _ = _ ∧ (residualArcsWithPackingVisits k p.edges first).2+
    (auxiliaryArcsWithPackingVisits support).2+4*p.labels.size+4 ≤ _
  refine ⟨rfl,?_⟩
  rw [(auxiliaryArcsWithPackingVisits_spec support).2]
  have hWork := h.2
  omega

/-- Replay the cover wrapper with the layout charges that remain after
the verifier and sweeps have been counted separately. The verifier and the
extractor each use their own split reconstruction in the original wrapper. -/
def coverFromFlowsWithLayoutVisits (p : Prepared) (ell : ℕ) (first second : List ℕ) :
    Option DecodedCover × ℕ :=
  if p.labels.size = 0 then (some ⟨0,Vector.replicate 0 []⟩,1)
  else
    let k := min ell p.labels.size
    let residual := residualArcsWithPackingVisits k p.edges first
    let matchVisits := residual.2+second.length+residual.1.length+3
    if second.length = 4*p.labels.size+2+residual.1.length then
      let recovery := recoverWithSetupVisits residual.1 second
      let split := packedArcsWithPackingVisits k p.edges
      let beforeExtract := matchVisits+recovery.2+split.2
      if SparseCertificate.checkPacked k k recovery.1 p.edges first then
        let rows := split.1.zipWith SparseCertificate.Row.mk first
        let out := (Transport.extractRows k rows).map fun slots =>
          ⟨k,slots.map (List.map p.label)⟩
        (out,beforeExtract+split.2+2*rows.length+2)
      else (none,beforeExtract)
    else (none,matchVisits)

theorem coverFromFlowsWithLayoutVisits_fst (p : Prepared) (ell : ℕ) (first second : List ℕ) :
    (coverFromFlowsWithLayoutVisits p ell first second).1 = coverFromFlows p ell first second := by
  let k := min ell p.labels.size
  have hR := (residualArcsWithPackingVisits_spec k p.edges first).1
  have hP := (recoverWithSetupVisits_spec (residualArcs k p.edges first) second).1
  have hSplit := (packedArcsWithPackingVisits_spec k p.edges).1
  unfold coverFromFlowsWithLayoutVisits coverFromFlows
  by_cases hN : p.labels.size = 0
  · simp only [hN,ite_true]
  · simp only [hN,ite_false,← show k = min ell p.labels.size from rfl,hR]
    split
    · simp only [coverFromCertificate,hN,ite_false,Transport.certifiedExtract,← show k = min ell p.labels.size from rfl,hP,hSplit]
      by_cases hCheck : SparseCertificate.checkPacked k k
          (recover (residualArcs k p.edges first) second) p.edges first = true
      · simp only [hCheck,ite_true]
      · simp only [ite_eq_right hCheck,Option.map_none]
    · rfl

theorem coverFromFlowsWithLayoutVisits_budget (p : Prepared) (ell : ℕ) (first second : List ℕ)
    (hSecond : (preparedPriceRequest p ell first).ReturnedOptimum second) :
    (coverFromFlowsWithLayoutVisits p ell first second).2 ≤ 391*p.labels.size+46*p.edges.length+123 := by
  let k := min ell p.labels.size
  let r := residualArcs k p.edges first
  let rMeasured := residualArcsWithPackingVisits k p.edges first
  let layout := packedArcsWithPackingVisits k p.edges
  let amounts := (arcs k (List.finRange p.labels.size) p.edges).zipWith SparseCertificate.Row.mk first
  have hR := residualArcsWithPackingVisits_spec k p.edges first
  have hRecover := (recoverWithSetupVisits_spec r second).2
  have hSplit := packedArcsWithPackingVisits_spec k p.edges
  have hResidualLength : r.length ≤ 2*(p.edges.length+6*p.labels.size+1) := by
    simpa only [r,arcs_length,List.length_finRange] using residualArcs_length k p.edges first
  have hPairLength : amounts.length ≤ p.edges.length+6*p.labels.size+1 := by
    simp only [amounts,List.length_zipWith,arcs_length,List.length_finRange]
    exact min_le_left _ _
  obtain ⟨q,hq,_⟩ := hSecond
  have hLength : second.length = 4*p.labels.size+2+(residualArcs k p.edges first).length := by
    rw [hq,Request.serialize,List.length_ofFn,preparedPriceRequest,auxiliaryArcs_length]
  have hLength' : second.length = 4*p.labels.size+2+r.length := hLength
  have hR' : rMeasured.2 ≤ 141*p.labels.size+20*p.edges.length+32 := hR.2
  have hSplit' : layout.2 = 45*p.labels.size+4*p.edges.length+12 := hSplit.2
  unfold coverFromFlowsWithLayoutVisits
  by_cases hN : p.labels.size = 0
  · simp [hN]
  · rw [ite_eq_right hN]
    simp only [← show k = min ell p.labels.size from rfl,hR.1,ite_eq_left hLength,hSplit.1]
    split
    · change rMeasured.2+second.length+r.length+3+
        (recoverWithSetupVisits r second).2+layout.2+layout.2+2*amounts.length+2 ≤ _
      omega
    · change rMeasured.2+second.length+r.length+3+
        (recoverWithSetupVisits r second).2+layout.2 ≤ _
      omega

/-- Non-dictionary scans in successful preparation. The raw filter and
insertion loop inspect the input list. The sorted-list materialization,
both edge encodings, inverse table writes and topological relabeling are
linear in the strict list and successful output dimensions. The separate
topological counter pays the worklist itself. -/
def preparationListLayoutVisits (records : List (ℕ × ℕ)) (p : Prepared) : ℕ :=
  let strict := (strictRecords records).length
  (3*records.length+3) + (3*strict+2) + (strict+1+p.labels.size) +
    (2*strict+2) + (2*p.labels.size+2) + (2*p.labels.size+1) + (2*strict+2)

def coverLayoutVisits (records : List (ℕ × ℕ)) (p : Prepared) (ell : ℕ) (first second : List ℕ) : ℕ :=
  preparationListLayoutVisits records p +
    (preparedSplitRequestWithPackingVisits p ell).2 +
    (preparedPriceRequestWithPackingVisits p ell first).2 +
    (coverFromFlowsWithLayoutVisits p ell first second).2

theorem coverLayoutVisits_budget {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (ell : ℕ) (first second : List ℕ)
    (hSecond : (preparedPriceRequest p ell first).ReturnedOptimum second) :
    coverLayoutVisits records p ell first second ≤ 1382*(records.length+1) := by
  have hN := hp.size_le
  have hM := hp.edges_length_eq
  have hR := strictRecords_length_le records
  have hFirst := (preparedSplitRequestWithPackingVisits_spec p ell).2
  have hPrice := (preparedPriceRequestWithPackingVisits_spec p ell first).2
  have hAfter := coverFromFlowsWithLayoutVisits_budget p ell first second hSecond
  unfold coverLayoutVisits preparationListLayoutVisits
  dsimp only
  omega

/-- Under the same solver contract, add all the remaining layout and
support-setup visits to the successful measured wrapper. -/
theorem coverWithMeasuredSolver_almostLinear_with_layout_visits
    (solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ)
    (W : ℕ → ℕ) (hW : Monotone W)
    (hSolve : ∀ {n} (q : Request n), n ≤ q.arcs.length+1 → q.DataBound (q.arcs.length+1) 1 →
      (solve q).2 ≤ W q.arcs.length) (hLinear : AlmostLinearWork W) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (records : List (ℕ × ℕ)) (p : Prepared)
      (ell : ℕ) (first second : List ℕ),
      prepare records = some p → p.labels.size ≠ 0 →
      (solve (preparedSplitRequest p ell)).1 = some first →
      (solve (preparedPriceRequest p ell first)).1 = some second →
      (preparedSplitRequest p ell).ReturnedOptimum first →
      (preparedPriceRequest p ell first).ReturnedOptimum second →
      let k := min ell p.labels.size
      let rows := (arcs k (List.finRange p.labels.size) p.edges).zipWith SparseCertificate.Row.mk first
      let result := coverWithMeasuredSolver solve records ell
      let prices := (recoverCounted (residualArcs k p.edges first) second).2
      let check := recoveredCertificateWithVisits p ell first second
      ∃ slots : Vector (List (Fin p.labels.size)) k, ∃ extractWork : ℕ,
        Transport.extractRowsWithWork k rows = some (slots,extractWork) ∧
        result.1 = some ⟨k,slots.map (List.map p.label)⟩ ∧ check.1 = true ∧
        (((result.2.dictionaryDispatches + result.2.solverCalls + result.2.solverWork +
          (prices.vertices + prices.rows + extractWork + (k+(∑ i : Fin k, slots[i.val].length)+1))) +
          (preparationTopologicalVisits records + check.2) +
          coverLayoutVisits records p ell first second : ℕ) : ℝ) ≤
          C*((records.length : ℝ)+1)^(1+ε) := by
  intro ε hε
  obtain ⟨C,hC,hWork⟩ :=
    coverWithMeasuredSolver_almostLinear_with_control_visits solve W hW hSolve hLinear ε hε
  refine ⟨C+1382,by positivity,?_⟩
  intro records p ell first second hp hn hCallFirst hCallSecond hFirst hSecond
  obtain ⟨slots,work,hRun,hOut,hCheck,hOther⟩ :=
    hWork records p ell first second hp hn hCallFirst hCallSecond hFirst hSecond
  have hLayout := coverLayoutVisits_budget (prepare_sound hp) ell first second hSecond
  have hLayoutReal : (coverLayoutVisits records p ell first second : ℝ) ≤
      1382*((records.length : ℝ)+1) := by exact_mod_cast hLayout
  have hx : 1 ≤ (records.length : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hScale : (records.length : ℝ)+1 ≤ ((records.length : ℝ)+1)^(1+ε) := by
    nth_rw 1 [← Real.rpow_one ((records.length : ℝ)+1)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  refine ⟨slots,work,hRun,hOut,hCheck,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add hOther (hLayoutReal.trans (mul_le_mul_of_nonneg_left hScale (by norm_num)))

end GreedyShortcuts.ChainCoverFlow.SparseInput
