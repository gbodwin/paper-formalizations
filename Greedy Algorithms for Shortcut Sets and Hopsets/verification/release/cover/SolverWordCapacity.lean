import CoverFromWordRAM

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput

/-- A solver realizing all requests must have positive word multiplier.
Even the empty request encodes a header and calls with its length. -/
theorem WordRAMCostedSolver.wordConstant_pos (solver : WordRAMCostedSolver) :
    0 < solver.wordConstant := by
  let empty : Request 0 := ⟨[],Vector.replicate 0 0⟩
  obtain ⟨out,hRuns,_⟩ := solver.realization empty
  rcases hRuns with ⟨fuel,hRun⟩
  by_contra! hc
  have hZero : solver.wordConstant = 0 := by omega
  have hWidth : WordRAM.wordSize solver.wordConstant empty.externalInstance.encode = 0 := by
    simp [WordRAM.wordSize,hZero]
  have hNonempty : empty.externalInstance.encode ≠ [] := by
    simp [MinCostFlow.Instance.encode]
  rw [hWidth] at hRun
  cases fuel with
  | zero => simp [WordRAM.run,WordRAM.exec] at hRun
  | succ k =>
    simp [WordRAM.run,WordRAM.exec,WordRAM.evalArgs,WordRAM.Expr.eval,hNonempty] at hRun

private theorem le_foldMax_of_mem {xs : List ℕ} {a : ℕ} (h : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons v tail ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private theorem WordRAMCostedSolver.fits_word (solver : WordRAMCostedSolver) (input : List ℕ)
    {a : ℕ} (h : a ≤ input.length+input.foldr max 0+2) :
    a < 2^WordRAM.wordSize solver.wordConstant input := by
  let size := input.length+input.foldr max 0+2
  have hWidth : Nat.log 2 size+1 ≤ WordRAM.wordSize solver.wordConstant input :=
    Nat.le_mul_of_pos_left _ solver.wordConstant_pos
  exact h.trans_lt ((Nat.lt_pow_succ_log_self (by decide) size).trans_le
    (Nat.pow_le_pow_right (by decide) hWidth))

/-- A decoded amount on either generated request is a word of the
solver machine, as well as a single limb of its external encoding. -/
theorem WordRAMCostedSolver.packedAmounts_fit (solver : WordRAMCostedSolver) {n : ℕ}
    (q : Request n) {values : List ℕ} (hData : q.DataBound (q.arcs.length+1) 1)
    (hOpt : q.ReturnedOptimum values) :
    ∀ a ∈ values, a < 2^WordRAM.wordSize solver.wordConstant q.externalInstance.encode := by
  intro a ha
  obtain ⟨amounts,rfl,hAmounts⟩ := hOpt
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  let input := q.externalInstance.encode
  let maxWord := input.foldr max 0
  let size := input.length+maxWord+2
  have hi : q.atRow i ∈ q.arcs := List.getElem_mem i.isLt
  have hAmount := (hAmounts.1.1 i).trans (hData.capacity _ hi)
  have hHeader : q.arcs.length ∈ input := by
    simp [input,MinCostFlow.Instance.encode]
  have hMax : q.arcs.length ≤ maxWord := le_foldMax_of_mem hHeader
  apply solver.fits_word input
  change _ ≤ size
  dsimp only [size]
  omega

private theorem encoded_edges_have_words (width : ℕ) (edges : List MinCostFlow.Edge) :
    8*edges.length ≤ (edges.flatMap (MinCostFlow.Edge.encode width)).length := by
  induction edges with
  | nil => simp
  | cons e tail ih =>
    have hRow : 8 ≤ (e.encode width).length := by
      simp only [MinCostFlow.Edge.encode,MinCostFlow.encodeInt,List.length_append,List.length_cons]
      omega
    simp only [List.flatMap_cons,List.length_cons,List.length_append,Nat.mul_succ]
    omega

/-- The encoded output and a separated one-word-per-row destination
fit into the verified solver's word-address space. -/
theorem WordRAMCostedSolver.packedOutputBuffer_fits (solver : WordRAMCostedSolver) {n : ℕ}
    (q : Request n) : 1+4*q.arcs.length < 2^WordRAM.wordSize solver.wordConstant q.externalInstance.encode := by
  let I := q.externalInstance
  have hEdges := encoded_edges_have_words I.limbWidth I.edges
  have hLen : 3+8*q.arcs.length ≤ I.encode.length := by
    have hm : I.edges.length = q.arcs.length := q.externalInstance_rows
    rw [hm] at hEdges
    simp only [MinCostFlow.Instance.encode,List.length_cons,List.length_append]
    omega
  exact solver.fits_word I.encode (by omega)

end GreedyShortcuts.ChainCoverFlow.SparseInput
