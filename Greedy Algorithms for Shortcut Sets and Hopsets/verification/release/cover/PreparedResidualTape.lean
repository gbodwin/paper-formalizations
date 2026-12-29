import EmitResidualRows

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput FlowPriceTransport

def residualRecord {n : ℕ} (a : Sweep.Arc n) : List ℕ := residualArcWords a.tail.val a.head.val a.cost

@[simp] theorem residualRecords_length {n : ℕ} (rows : List (Sweep.Arc n)) :
    (rows.flatMap residualRecord).length = 4*rows.length := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
      residualRecord,residualArcWords,ih]
    omega

/-- The original encoder's field tape carries the exact split rows in
order, immediately after its two header records. -/
theorem splitRows_on_request_tape {n tape : ℕ} (q : Request n) {mem : ℕ → ℕ}
    (h : ListAt mem tape (fieldsInput (requestFields q.externalInstance))) :
    ListAt mem (tape+6) (splitRowTape q.arcs) := by
  have hFields : requestFields q.externalInstance =
      [.unsigned n,.unsigned q.arcs.length]++q.arcs.flatMap splitRowFields++q.supply.toList.map .signed := by
    simp only [requestFields,Request.externalInstance,MinCostFlow.Instance.m,List.length_map,List.flatMap_map]
    rfl
  rw [hFields,fieldsInput,List.flatMap_append,List.flatMap_append,List.flatMap_assoc] at h
  have hParsed : ListAt mem tape
      ([0,n,0,0,q.arcs.length,0]++splitRowTape q.arcs++fieldsInput (q.supply.toList.map .signed)) := h
  have hRows := (listAt_append.mp (listAt_append.mp hParsed).1).2
  exact hRows

private def compactSplitRow {n : ℕ} (a : Arc (Fin n)) : BoundedArc (4*n+2) :=
  ⟨⟨compactIndex n a.tail,compactIndex n a.head,a.price⟩,a.limit⟩

/-- The machine order and both signed costs agree with the original
price-recovery input, including rows with zero, one, or two residual arcs. -/
theorem preparedResidualWords (p : Prepared) (ell : ℕ) (values : List ℕ) :
    residualWords ((preparedSplitRequest p ell).arcs.zip values) =
      (residualArcs (min ell p.labels.size) p.edges values).flatMap residualRecord := by
  let n := p.labels.size
  let index := compactIndex n
  let step (a : Arc (Fin n)) (v : ℕ) : List (Sweep.Arc (4*n+2)) :=
    (if v < a.limit then [⟨index a.tail,index a.head,a.price⟩] else []) ++
    (if 0 < v then [⟨index a.head,index a.tail,-a.price⟩] else [])
  let rows := arcs (min ell n) (List.finRange n) p.edges
  change residualWords ((rows.map compactSplitRow).zip values) =
    ((rows.zip values).flatMap (fun r => step r.1 r.2)).flatMap residualRecord
  induction rows generalizing values with
  | nil => rfl
  | cons a rest ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      change residualRowWords (compactSplitRow a) value++residualWords ((rest.map compactSplitRow).zip values) =
        (step a value++(rest.zip values).flatMap (fun r => step r.1 r.2)).flatMap residualRecord
      rw [List.flatMap_append,ih]
      congr 1
      by_cases hForward : value < a.limit <;> by_cases hBackward : 0 < value <;>
        simp [step,index,compactSplitRow,residualRecord,residualRowWords,
          forwardResidualWords,reverseResidualWords,hForward,hBackward]

/-- Scan the first solver's actual decoded vector against the preserved
primary field tape and emit exactly the residual records of the second call. -/
theorem emitPreparedResidual_runs (p : Prepared) (ell : ℕ) (values : List ℕ)
    {w arcProc rowProc tape flow dest pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (hRow : host.procs[rowProc]? = some (emitResidualRow arcProc))
    (hArc : host.procs[arcProc]? = some emitResidualArc)
    (hTape : ListAt mem tape (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)))
    (hAmounts : ListAt mem flow values) (hOpt : (preparedSplitRequest p ell).ReturnedOptimum values)
    (hTapeBelow : tape+6+15*(preparedSplitRequest p ell).arcs.length ≤ dest)
    (hFlowBelow : flow+values.length ≤ dest)
    (hFit : dest+4*(residualArcs (min ell p.labels.size) p.edges values).length < 2^w) :
    let q := preparedSplitRequest p ell
    let rs := residualArcs (min ell p.labels.size) p.edges values
    let output := rs.flatMap residualRecord
    ∃ finish steps, Runs w host bits (emitResidualRows rowProc)
        (startState [tape+6,flow,dest,q.arcs.length] mem pos) (.returned (dest+4*rs.length)) finish steps ∧
      ListAt finish.mem dest output ∧
      (∀ a, a < dest ∨ dest+4*rs.length ≤ a → finish.mem a = mem a) ∧
      finish.pos = pos ∧ steps ≤ 135*q.arcs.length+5 := by
  let q := preparedSplitRequest p ell
  let rs := residualArcs (min ell p.labels.size) p.edges values
  let rows := q.arcs.zip values
  have hValueLen : values.length = q.arcs.length := by
    obtain ⟨amounts,hEq,_⟩ := hOpt
    simp [q,hEq,Request.serialize]
  have hP : rows.map Prod.fst = q.arcs := List.map_fst_zip hValueLen.ge
  have hA : rows.map Prod.snd = values := List.map_snd_zip hValueLen.le
  have hLength : rows.length = q.arcs.length := by simp [rows,hValueLen]
  have hData : residualWords rows = rs.flatMap residualRecord := preparedResidualWords p ell values
  have hOutputLen : (residualWords rows).length = 4*rs.length := by rw [hData,residualRecords_length]
  obtain ⟨finish,steps,hRun,hOutput,hFrame,hPos,hCost⟩ :=
    emitResidualRows_runs (w := w) (bits := bits) (pos := pos)
      (src := tape+6) (flow := flow) (dest := dest) rows hRow hArc
      (hP.symm ▸ splitRows_on_request_tape q hTape) (hA.symm ▸ hAmounts)
      (by simpa only [hLength] using hTapeBelow) (by simpa only [hLength,← hValueLen] using hFlowBelow)
      (by simpa only [hOutputLen] using hFit)
  rw [hLength,hOutputLen] at hRun
  rw [hData] at hOutput
  rw [hOutputLen] at hFrame
  rw [hLength] at hCost
  exact ⟨finish,steps,hRun,hOutput,hFrame,hPos,hCost⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
