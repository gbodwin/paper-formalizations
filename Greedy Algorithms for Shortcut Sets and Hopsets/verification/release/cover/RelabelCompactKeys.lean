import RelabelCompactPair

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.DynSpanner.Program

def indexPairs (labels : List ℕ) (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  rows.map (fun e => (labels.idxOf e.1,labels.idxOf e.2))

private def relabelArgs : List Expr := [.reg 0,.reg 1,.reg 2,.reg 3,.reg 4]

private def advancePair : Stmt :=
  .assign 2 (.bin .add (.reg 2) (.const 1)) ;;
  .assign 4 (.bin .add (.reg 4) (.const 2)) ;;
  .assign 5 (.bin .sub (.reg 5) (.const 1))

private def relabelStep (rowProc : ℕ) : Stmt := .seq (.call 6 rowProc relabelArgs) advancePair

/-- Convert each sorted raw edge key to two compact vertex indices. -/
def relabelCompactKeys (rowProc : ℕ) : Stmt := .loop (.reg 5) (relabelStep rowProc)

theorem relabelCompactKeys_runs {w radix sortBase rowProc a : ℕ}
    {host : Program} {bits : ℕ → Bool} (labels : List ℕ) (rows : List (ℕ × ℕ))
    (hSort : host.HasAt sortBase (sortProcs sortBase))
    (hProc : host.procs[rowProc]? = some (relabelCompactPair sortBase))
    (hBits : 16 ≤ 2^w) (hOrder : labels.Pairwise (· < ·))
    (hWords : ∀ x ∈ labels, x < 2^w)
    (hPairs : ∀ e ∈ rows, e.1 ∈ labels ∧ e.2 ∈ labels ∧ e.2 < radix)
    {st : State} {src dest : ℕ}
    (hA : st.regs 0 = a) (hN : st.regs 1 = labels.length)
    (hSrc : st.regs 2 = src) (hB : st.regs 3 = radix)
    (hDest : st.regs 4 = dest) (hCount : st.regs 5 = rows.length)
    (hLabels : ListAt st.mem a labels) (hKeys : ListAt st.mem src (rows.map (compactEdgeKey radix)))
    (hLabelBelow : a+labels.length ≤ dest) (hKeyBelow : src+rows.length ≤ dest)
    (hFit : dest+2*rows.length < 2^w) :
    ∃ finish work, Runs w host bits (relabelCompactKeys rowProc) st .normal finish work ∧
      ListAt finish.mem dest (endpointWords (indexPairs labels rows)) ∧
      (∀ i, i < dest ∨ dest+2*rows.length ≤ i → finish.mem i = st.mem i) ∧
      finish.regs 2 = src+rows.length ∧ finish.regs 4 = dest+2*rows.length ∧
      (∀ i, 7 ≤ i → finish.regs i = st.regs i) ∧
      work ≤ (90*(Nat.log 2 (labels.length+1)+1)+96)*rows.length+2 := by
  induction rows generalizing st src dest with
  | nil =>
    refine ⟨st,2,?_,listAt_nil _ _,fun _ _ => rfl,?_,?_,fun _ _ => rfl,by omega⟩
    · exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hCount,rfl,rfl,rfl⟩)
    · simpa using hSrc
    · simpa using hDest
  | cons e rest ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨hu,hv,hRadix⟩ := hPairs (u,v) List.mem_cons_self
    change ListAt st.mem src (compactEdgeKey radix (u,v)::rest.map (compactEdgeKey radix)) at hKeys
    obtain ⟨hKey,hRest⟩ := listAt_cons.mp hKeys
    have hOne : 1 < 2^w := by omega
    have hTwo : 2 < 2^w := by omega
    simp only [List.length_cons] at hFit hKeyBelow hCount
    obtain ⟨packed,pairCost,hPairRun,hPair,hPairFrame,hPairCost⟩ :=
      relabelCompactPair_runs (w := w) (bits := bits) (a := a) (cursor := src) (dest := dest) (pos := st.pos)
        labels hSort hBits hLabels hOrder hWords hu hv hRadix hKey (by omega) (by omega)
    let inside := {packed with regs := Function.update st.regs 6 0}
    have hEval : evalArgs w st relabelArgs = some [a,labels.length,src,radix,dest] := by
      simp [relabelArgs,evalArgs,Expr.eval,hA,hN,hSrc,hB,hDest]
    have hCall : Runs w host bits (.call 6 rowProc relabelArgs) st .normal inside (pairCost+6) :=
      runs_call_iff.mpr ⟨_,_,.normal,packed,pairCost,hEval,hProc,hPairRun,rfl,rfl,
        by simp [relabelArgs,argsSize,Expr.size]; omega⟩
    let moved := Function.update (Function.update inside.regs 2 (src+1)) 4 (dest+2)
    let mid := {inside with regs := Function.update moved 5 rest.length}
    have hMove : Runs w host bits advancePair inside .normal mid 14 := by
      have hStepSrc : src+1 < 2^w := by omega
      have hStepDest : dest+2 < 2^w := by omega
      have hStepCount : rest.length < 2^w := by omega
      refine ⟨3,?_⟩
      simp [advancePair,exec,Expr.eval,Expr.size,BinOp.eval,hSrc,hDest,hCount,inside,moved,mid,
        hOne,hTwo,hStepSrc,hStepDest,hStepCount]
    have hStep : Runs w host bits (relabelStep rowProc) st .normal mid (pairCost+21) :=
      runs_seq_iff.mpr (Or.inr ⟨inside,pairCost+6,14,hCall,hMove,by omega⟩)
    have hmLabels : ListAt mid.mem a labels := by
      intro i hi
      exact (hPairFrame (a+i) (Or.inl (by omega))).trans (hLabels i hi)
    have hmKeys : ListAt mid.mem (src+1) (rest.map (compactEdgeKey radix)) := by
      intro i hi
      have h := hi
      rw [List.length_map] at h
      exact (hPairFrame _ (Or.inl (by omega))).trans (hRest i hi)
    obtain ⟨finish,restCost,hRun,hOutput,hFrame,hEndSrc,hEndDest,hEndRegs,hEndCost⟩ :=
      ih (fun q hq => hPairs q (List.mem_cons_of_mem _ hq))
        (st := mid) (src := src+1) (dest := dest+2)
        (by simp [mid,moved,inside,hA]) (by simp [mid,moved,inside,hN]) (by simp [mid,moved])
        (by simp [mid,moved,inside,hB]) (by simp [mid,moved]) (by simp [mid]) hmLabels hmKeys
        (by omega) (by omega) (by omega)
    refine ⟨finish,pairCost+restCost+23,?_,?_,?_,?_,?_,?_,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨rest.length+1,mid,pairCost+21,restCost,
        by simp [Expr.eval,hCount],by simp,hStep,hRun,by simp [Expr.size]; omega⟩))
    · change ListAt finish.mem dest ([labels.idxOf u,labels.idxOf v]++endpointWords (indexPairs labels rest))
      apply listAt_append.mpr
      refine ⟨?_,hOutput⟩
      intro i hi
      have hI : i < 2 := hi
      exact (hFrame (dest+i) (Or.inl (by omega))).trans (hPair i hi)
    · intro i hi
      change i < dest ∨ dest+2*(rest.length+1) ≤ i at hi
      exact (hFrame i (by omega)).trans (hPairFrame i (by omega))
    · change finish.regs 2 = src+(rest.length+1)
      exact hEndSrc.trans (by omega)
    · change finish.regs 4 = dest+2*(rest.length+1)
      exact hEndDest.trans (by omega)
    · intro i hi
      exact (hEndRegs i hi).trans (by simp [mid,moved,inside,show i ≠ 2 by omega,
        show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega])
    · let rowWork := 90*(Nat.log 2 (labels.length+1)+1)
      change pairCost ≤ rowWork+73 at hPairCost
      change restCost ≤ (rowWork+96)*rest.length+2 at hEndCost
      change pairCost+restCost+23 ≤ (rowWork+96)*(rest.length+1)+2
      rw [Nat.mul_succ]
      omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
