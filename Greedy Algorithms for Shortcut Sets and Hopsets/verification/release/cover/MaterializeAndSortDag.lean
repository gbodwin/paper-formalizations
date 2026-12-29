import AllocateTopologicalWorkspace

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.DynSpanner.Program MinCostFlow.Spanner
open DirectedPaths CanonicalSegments SimpleGraph
open LinearDistancePreservers.ConsistentTiebreaking

private def finPairs {n : ℕ} (rows : List (ℕ × ℕ))
    (h : ∀ e ∈ rows, e.1 < n ∧ e.2 < n) : List (Fin n × Fin n) :=
  rows.pmap (fun e he => (⟨e.1,he.1⟩,⟨e.2,he.2⟩)) h

private theorem finPairs_values {n : ℕ} (rows : List (ℕ × ℕ))
    (h : ∀ e ∈ rows, e.1 < n ∧ e.2 < n) : topologicalPairs (finPairs rows h) = rows := by
  induction rows with
  | nil => rfl
  | cons e rest ih =>
    let hRest (a : ℕ × ℕ) (ha : a ∈ rest) := h a (List.mem_cons_of_mem e ha)
    change e::topologicalPairs (finPairs rest hRest) = e::rest
    rw [ih]

private theorem acyclic_of_rank {V : Type*} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} (rank : V → ℕ) (hRank : ∀ u v, G u v → rank u < rank v) : Acyclic G := by
  have hWalk {u v : V} (p : DWalk u v) (hp : Allowed G p) : rank u ≤ rank v := by
    induction p with
    | nil => exact le_rfl
    | cons ha q ih =>
      obtain ⟨hFirst,hRest⟩ := (allowed_cons G ha q).mp hp
      exact (hRank _ _ hFirst).le.trans (ih hRest)
  intro s p hp
  cases p with
  | nil => rfl
  | cons ha q =>
    obtain ⟨hFirst,hRest⟩ := (allowed_cons G ha q).mp hp
    exact (Nat.not_lt_of_ge (hWalk q hRest) (hRank _ _ hFirst)).elim

/-- One native pipeline compacts the endpoint tape, computes its actual
workspace boundaries, and emits a topological order of the compact indices. -/
def materializeAndSortDag (translateBase rowProc zeroBase : ℕ) : Stmt :=
  materializeCompactInput translateBase rowProc ;; allocateTopologicalWorkspace ;; sortIndexedEdges zeroBase

theorem materializeAndSortDag_runs {w radix sortBase translateBase opsBase rowProc zeroBase src pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (space : CompactSortSpace)
    (records : List (ℕ × ℕ)) (rank : ℕ → ℕ)
    (hRank : ∀ e ∈ records, e.1 ≠ e.2 → rank e.1 < rank e.2)
    (hSort : host.HasAt sortBase (sortProcs sortBase))
    (hTranslate : host.HasAt translateBase (gtProcs sortBase opsBase))
    (hRow : host.procs[rowProc]? = some (relabelCompactPair sortBase))
    (hZero : host.HasAt zeroBase zeroRangeProcs)
    (hCap : 16 ≤ 2^w) (hRadix : radix^2 ≤ 2^w)
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix)
    (hSpace : space.Fits records.length w) (hSource : src+2*records.length ≤ space.keysSource)
    (hRoom : space.labelsScratch+14*records.length < 2^w)
    (hInput : ListAt mem src (endpointWords records)) :
    let args := [src,records.length,space.keysSource,space.labelsSource,radix,0,0,
      space.keysDest,space.labelsDest,space.keysScratch,space.labelsScratch]
    let labels := sortedLabels records
    let rows := indexPairs labels (decodedKeys radix records)
    let cursor := space.labelsScratch+2*(keepStrict records).length
    let layout := topologicalLayoutFor cursor labels.length rows.length
    ∃ (after : WordRAM.State) (work : ℕ) (order : List (Fin labels.length)),
      Runs w host bits (materializeAndSortDag translateBase rowProc zeroBase) (startState args mem pos)
        .normal after work ∧
      ListAt after.mem space.labelsDest labels ∧ ListAt after.mem cursor (endpointWords rows) ∧
      ListAt after.mem layout.output (order.map Fin.val) ∧
      order.Nodup ∧ (∀ v, v ∈ order) ∧ order.Pairwise (fun u v => (v.val,u.val) ∉ rows) ∧
      after.regs 14 = layout.output ∧ after.regs 15 = labels.length ∧ after.regs 16 = cursor ∧
      after.regs 3 = layout.arrays.heads ∧
      (∀ i, i < space.keysSource ∨ space.labelsScratch+14*records.length ≤ i → after.mem i = mem i) ∧
      work ≤ 429*records.length+840*records.length*(Nat.log 2 (2*records.length+1)+1)+411 := by
  let R := records.length
  let kept := (keepStrict records).length
  let labels := sortedLabels records
  let rows := indexPairs labels (decodedKeys radix records)
  let cursor := space.labelsScratch+2*kept
  let layout := topologicalLayoutFor cursor labels.length rows.length
  have hKept : kept ≤ R := keepStrict_length_le records
  have hN : labels.length ≤ 2*kept := by
    dsimp only [labels,kept]
    rw [sortedLabels,vertsOf_length,← endpointWords_length]
    exact List.toFinset_card_le _
  have hM : rows.length ≤ kept := by
    dsimp only [rows,kept]
    rw [indexPairs,List.length_map,decodedKeys,List.length_map,sortedKeys,vertsOf_length,
      ← List.length_map (f := compactEdgeKey radix)]
    exact List.toFinset_card_le _
  have hRows (e : ℕ × ℕ) (he : e ∈ rows.reverse) : e.1 < labels.length ∧ e.2 < labels.length :=
    indexedKeys_in_bounds hRange (List.mem_reverse.mp he)
  let edges := finPairs rows.reverse hRows
  have hEdges : rows.reverse = topologicalPairs edges := (finPairs_values _ _).symm
  let compactRank (v : Fin labels.length) := rank (labels.getD v.val 0)
  have hEdgeRank (u v : Fin labels.length) (he : (u,v) ∈ edges) : compactRank u < compactRank v := by
    have hIndexed : (u.val,v.val) ∈ topologicalPairs edges := List.mem_map.mpr ⟨(u,v),he,rfl⟩
    rw [← hEdges] at hIndexed
    exact indexedKeys_respect_rank hRange rank hRank (List.mem_reverse.mp hIndexed)
  have hDag : Acyclic (fun u v => (u,v) ∈ edges) := acyclic_of_rank compactRank hEdgeRank
  have hLoop (u : Fin labels.length) : (u,u) ∉ edges :=
    fun h => (Nat.lt_irrefl (compactRank u)) (hEdgeRank u u h)
  have hTopoLimit : cursor+4*labels.length+4*rows.length < 2^w := by dsimp only [cursor,R] at *; omega
  have hTopoFit := topologicalLayoutFor_fits hTopoLimit
  have ⟨hSourceK,hSourceL,hDestK,hDestL,hScratchK,_⟩ := hSpace
  obtain ⟨compact,compWork,hCompact,hLabels,hTape,hCountM,hCountN,hCursor,hCompFrame,hCompWork⟩ :=
    materializeCompactInput_runs (bits := bits) (pos := pos) space records hSort hTranslate hRow
      hCap hRadix hRange hSpace hSource (by omega) hInput
  have hCompCount : compact.regs 7 = rows.length := by simpa [rows,indexPairs] using hCountM
  obtain ⟨start,hAllocate,hAllocMem,_,hArgs,hSize,hStack,hOutput,hCount,hSrc⟩ :=
    allocateTopologicalWorkspace_runs (host := host) (bits := bits) hCap hTopoLimit hCompCount hCountN hCursor
  have hStartTape : ListAt start.mem cursor (endpointWords rows) := by rw [hAllocMem]; exact hTape
  obtain ⟨after,sortWork,order,hSortRun,hNodup,hAll,hTopo,hOrder,hFinalN,hFinalOut,hFinalSrc,hFinalHead,
    hSortFrame,hSortWork⟩ :=
    sortIndexedDag_runs (bits := bits) rows edges hEdges hDag hLoop hZero hCap hTopoFit
      hStartTape hSize hStack hOutput hCount hSrc hArgs
  have hTail : Runs w host bits (allocateTopologicalWorkspace ;; sortIndexedEdges zeroBase)
      compact .normal after (46+sortWork+1) :=
    runs_seq_iff.mpr (Or.inr ⟨start,_,_,hAllocate,hSortRun,rfl⟩)
  have hHead : layout.arrays.heads = cursor+2*rows.length := rfl
  have hLimit : layout.output+labels.length = cursor+4*labels.length+4*rows.length :=
    topologicalLayoutFor_limit _ _ _
  have hLabelEnd : space.labelsDest+labels.length ≤ cursor := by dsimp only [cursor]; omega
  have hTopEnd : layout.output+labels.length ≤ space.labelsScratch+14*R := by
    rw [hLimit]
    dsimp only [cursor]
    omega
  have hTopStart : space.keysSource ≤ layout.arrays.heads := by
    rw [hHead]
    dsimp only [cursor]
    omega
  change ∀ i, i < layout.arrays.heads ∨ layout.output+labels.length ≤ i → after.mem i = start.mem i at hSortFrame
  refine ⟨after,compWork+(46+sortWork+1)+1,order,
    runs_seq_iff.mpr (Or.inr ⟨compact,_,_,hCompact,hTail,rfl⟩),?_,?_,hOrder,hNodup,hAll,?_,
    hFinalOut,hFinalN,hFinalSrc,hFinalHead,?_,?_⟩
  · intro i hi
    change i < labels.length at hi
    rw [hSortFrame (space.labelsDest+i) (Or.inl (by omega)),hAllocMem]
    exact hLabels i hi
  · intro i hi
    change i < (endpointWords rows).length at hi
    rw [endpointWords_length] at hi
    rw [hSortFrame (cursor+i) (Or.inl (by omega)),hAllocMem]
    exact hTape i (by simpa using hi)
  · apply hTopo.imp
    intro u v hNo hRow
    have hMap : (v.val,u.val) ∈ topologicalPairs edges := hEdges ▸ List.mem_reverse.mpr hRow
    obtain ⟨⟨a,b⟩,hab,hPair⟩ := List.mem_map.mp hMap
    have ha : a=v := Fin.ext (congrArg Prod.fst hPair)
    have hb : b=u := Fin.ext (congrArg Prod.snd hPair)
    exact hNo (ha ▸ hb ▸ hab)
  · intro i hi
    change i < space.keysSource ∨ space.labelsScratch+14*R ≤ i at hi
    rw [hSortFrame i (by omega),hAllocMem]
    exact hCompFrame i (by dsimp only [R] at *; omega)
  · change compWork+(46+sortWork+1)+1 ≤ 429*R+840*R*(Nat.log 2 (2*R+1)+1)+411
    change compWork ≤ 149*R+840*R*(Nat.log 2 (2*R+1)+1)+313 at hCompWork
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
