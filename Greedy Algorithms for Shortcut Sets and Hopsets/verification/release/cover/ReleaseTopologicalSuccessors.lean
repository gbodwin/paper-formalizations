import ReleaseTopologicalNeighbor

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.Spanner

/-- Model the degree updates and stack suffix in the order of the links. -/
def releaseSuccessors (u : ℕ) : List (ℕ × ℕ) → (ℕ → ℕ) → (ℕ → ℕ) × List ℕ
  | [], degree => (degree,[])
  | e::rest, degree =>
    if e.1 = u then
      let d := degree e.2
      let next := releaseSuccessors u rest (Function.update degree e.2 (d-1))
      (next.1,releasedReadyWord d e.2++next.2)
    else releaseSuccessors u rest degree

def releaseTopologicalSuccessors : Stmt := .loop (.reg 8) releaseTopologicalNeighbor

def TopoArrays.LinksAt (space : TopoArrays) (mem : ℕ → ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  ∀ newer e older, rows.reverse = newer++e::older →
    mem (space.links+older.length) = topoHead e.1 older

private theorem releasedReadyWord_length_le (d v : ℕ) : (releasedReadyWord d v).length ≤ 1 := by
  unfold releasedReadyWord
  split <;> simp

theorem releaseSuccessors_stack_growth_le (u : ℕ) (rows : List (ℕ × ℕ)) (degree : ℕ → ℕ) :
    (releaseSuccessors u rows degree).2.length ≤ rows.length := by
  induction rows generalizing degree with
  | nil => rfl
  | cons e rest ih =>
    rw [releaseSuccessors,List.length_cons]
    split
    · rw [List.length_append]
      have hHead := releasedReadyWord_length_le (degree e.2) e.2
      have hRest := ih (Function.update degree e.2 (degree e.2-1))
      omega
    · exact (ih degree).trans (Nat.le_succ _)

private theorem neighbor_frame {n : ℕ} {space : TopoArrays} {mem : ℕ → ℕ}
    {oldDegree v stack : ℕ} (hv : v < n) {addr : ℕ}
    (hDegree : addr < space.degrees ∨ space.degrees+n ≤ addr)
    (hStack : addr < stack ∨ stack+(releasedReadyWord oldDegree v).length ≤ addr) :
    releaseNeighborMemory mem (space.degrees+v) stack oldDegree v addr = mem addr := by
  have hNe : addr ≠ space.degrees+v := by omega
  unfold releaseNeighborMemory
  by_cases h : oldDegree-1=0
  · have hs : addr < stack ∨ stack+1 ≤ addr := by simpa [releasedReadyWord,h] using hStack
    rw [ite_eq_left h,Function.update_of_ne (by omega),Function.update_of_ne hNe]
  · rw [ite_eq_right h,Function.update_of_ne hNe]

private theorem neighbor_degree {n base stack v : ℕ} {degree : ℕ → ℕ} {mem : ℕ → ℕ}
    (hIn : ∀ i < n, mem (base+i) = degree i) (hBelow : base+n ≤ stack)
    (i : ℕ) (hi : i < n) :
    releaseNeighborMemory mem (base+v) stack (degree v) v (base+i) =
      Function.update degree v (degree v-1) i := by
  have hWrite : releaseNeighborMemory mem (base+v) stack (degree v) v (base+i) =
      Function.update mem (base+v) (degree v-1) (base+i) := by
    unfold releaseNeighborMemory
    split
    · rw [Function.update_of_ne (show base+i ≠ stack by omega)]
    · rfl
  rw [hWrite]
  by_cases he : i=v
  · subst i
    simp
  · rw [Function.update_of_ne (show base+i ≠ base+v by omega),Function.update_of_ne he]
    exact hIn i hi

private theorem neighbor_emitted (mem : ℕ → ℕ) (base stack d v : ℕ) :
    ListAt (releaseNeighborMemory mem base stack d v) stack (releasedReadyWord d v) := by
  by_cases h : d-1=0
  · simp [releaseNeighborMemory,releasedReadyWord,h,listAt_cons,listAt_nil]
  · simp [releasedReadyWord,h,listAt_nil]

/-- Traverse the actual successor list of `u`. The `newer` prefix is
outside the list being traversed. An input row with another tail takes
no machine step. -/
theorem releaseTopologicalSuccessors_runs {w n u src stack : ℕ} {space : TopoArrays}
    {host : Program} {bits : ℕ → Bool} {st : State} (rows : List (ℕ × ℕ))
    (newer rest : List (ℕ × ℕ)) (degree : ℕ → ℕ)
    (hSplit : rows.reverse = newer++rest)
    (hCap : 16 ≤ 2^w) (hFit : space.Fits w n rows.length)
    (hSource : src+2*rows.length ≤ space.heads) (hTape : ListAt st.mem src (endpointWords rows))
    (hRows : ∀ e ∈ rows, e.1 < n ∧ e.2 < n) (hLinks : space.LinksAt st.mem rows)
    (hDegree : ∀ v < n, st.mem (space.degrees+v) = degree v)
    (hDegreeWords : ∀ v < n, degree v ≤ rows.length)
    (hStackBelow : space.links+rows.length ≤ stack) (hStackFit : stack+rest.length < 2^w)
    (hSrc : st.regs 16 = src) (h4 : st.regs 4 = space.degrees) (h5 : st.regs 5 = space.links)
    (hPtr : st.regs 8 = topoHead u rest) (hStack : st.regs 13 = stack) :
    let next := releaseSuccessors u rest degree
    ∃ after work, Runs w host bits releaseTopologicalSuccessors st .normal after work ∧
      (∀ v < n, after.mem (space.degrees+v) = next.1 v) ∧
      ListAt after.mem stack next.2 ∧ after.regs 8 = 0 ∧ after.regs 13 = stack+next.2.length ∧
      after.pos = st.pos ∧
      (∀ i, i ≠ 0 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 13 → after.regs i = st.regs i) ∧
      (∀ addr, (addr < space.degrees ∨ space.degrees+n ≤ addr) →
        addr < stack ∨ stack+next.2.length ≤ addr → after.mem addr = st.mem addr) ∧
      work ≤ 50*(rest.countP fun e => e.1 == u)+2 := by
  induction rest generalizing st stack newer degree with
  | nil =>
    refine ⟨st,2,?_,hDegree,listAt_nil _ _,hPtr,by simpa [releaseSuccessors] using hStack,
      rfl,fun _ _ _ _ _ _ _ => rfl,fun _ _ _ => rfl,by omega⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hPtr,topoHead],rfl,rfl,rfl⟩)
  | cons row rest ih =>
    have hRest : rows.reverse = (newer++[row])++rest := by simpa [List.append_assoc] using hSplit
    by_cases hTail : row.1 = u
    swap
    · have hRemain : stack+rest.length < 2^w := by simp only [List.length_cons] at hStackFit; omega
      simpa [releaseSuccessors,hTail] using
        ih (st := st) (stack := stack) (newer++[row]) degree hRest hTape hLinks hDegree hDegreeWords
          hStackBelow hRemain hSrc h4 h5 (by simpa [topoHead,hTail] using hPtr) hStack
    have hMemRow : row ∈ rows := List.mem_reverse.mp (by rw [hSplit]; simp)
    have ⟨_,hVertex⟩ := hRows row hMemRow
    have hLen := congrArg List.length hSplit
    simp only [List.length_reverse,List.length_append,List.length_cons] at hLen
    have hSlot : rest.length < rows.length := by omega
    have ⟨hHeads,hDegrees,hLinkFit⟩ := hFit
    have hValueFit : degree row.2 < 2^w := (hDegreeWords row.2 hVertex).trans_lt (by omega)
    have hFirst : st.regs 8 = rest.length+1 := by simpa [topoHead,hTail] using hPtr
    have hLink : st.mem (space.links+rest.length) = topoHead u rest := by
      simpa only [hTail] using hLinks newer row rest hSplit
    obtain ⟨mid,firstWork,hRunFirst,hMidMem,hMidPtr,hMidStack,hMidPos,hMidKeep,hFirstWork⟩ :=
      releaseTopologicalNeighbor_runs (host := host) (bits := bits) hCap hFit hSource hSlot hVertex
        hValueFit (by simp only [List.length_cons] at hStackFit; omega) hSrc h5 h4 hFirst hStack hLink
        (topological_tape_row hTape hSplit).2 (hDegree row.2 hVertex)
    let emission := releasedReadyWord (degree row.2) row.2
    let nextDegree := Function.update degree row.2 (degree row.2-1)
    have hEmitLen : emission.length ≤ 1 := releasedReadyWord_length_le _ _
    have hMidFrame (addr : ℕ) (hd : addr < space.degrees ∨ space.degrees+n ≤ addr)
        (he : addr < stack ∨ stack+emission.length ≤ addr) : mid.mem addr = st.mem addr := by
      rw [hMidMem]
      exact neighbor_frame hVertex hd he
    have hMidTape : ListAt mid.mem src (endpointWords rows) := by
      intro i hi
      rw [endpointWords_length] at hi
      exact (hMidFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hTape i (by simpa using hi))
    have hMidLinks : space.LinksAt mid.mem rows := by
      intro a e b h
      have hL := congrArg List.length h
      simp only [List.length_reverse,List.length_append,List.length_cons] at hL
      exact (hMidFrame _ (Or.inr (by omega)) (Or.inl (by omega))).trans (hLinks a e b h)
    have hMidDegrees (v : ℕ) (hv : v < n) : mid.mem (space.degrees+v) = nextDegree v := by
      rw [hMidMem]
      exact neighbor_degree hDegree (by omega) v hv
    have hMidDegreeWords (v : ℕ) (hv : v < n) : nextDegree v ≤ rows.length := by
      by_cases he : v = row.2
      · subst v
        simpa [nextDegree] using (Nat.sub_le (degree row.2) 1).trans (hDegreeWords _ hv)
      · unfold nextDegree
        rw [Function.update_of_ne he]
        exact hDegreeWords v hv
    have hMidOut : ListAt mid.mem stack emission := by
      rw [hMidMem]
      exact neighbor_emitted _ _ _ _ _
    have hKeep (i : ℕ) (h0 : i ≠ 0) (h6 : i ≠ 6) (h7 : i ≠ 7) (h8 : i ≠ 8) (h9 : i ≠ 9)
        (h13 : i ≠ 13) : mid.regs i = st.regs i := hMidKeep i h0 h6 h7 h8 h9 h13
    obtain ⟨after,tailWork,hTailRun,hTailDegree,hTailOut,hTailPtr,hTailStack,hTailPos,hTailKeep,hTailFrame,hTailWork⟩ :=
      ih (st := mid) (stack := stack+emission.length) (newer++[row]) nextDegree hRest
        hMidTape hMidLinks hMidDegrees hMidDegreeWords (by omega) (by simp only [List.length_cons] at hStackFit; omega)
        ((hKeep 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSrc)
        ((hKeep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4)
        ((hKeep 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5)
        hMidPtr hMidStack
    dsimp only
    rw [releaseSuccessors,ite_eq_left hTail]
    refine ⟨after,firstWork+tailWork+2,?_,hTailDegree,?_,hTailPtr,?_,hTailPos.trans hMidPos,?_,?_,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨rest.length+1,mid,firstWork,tailWork,
        by simp [Expr.eval,hFirst],by simp,hRunFirst,hTailRun,by simp [Expr.size]; omega⟩))
    · apply listAt_append.mpr
      refine ⟨?_,hTailOut⟩
      intro i hi
      change i < emission.length at hi
      exact (hTailFrame _ (Or.inr (by omega)) (Or.inl (by omega))).trans (hMidOut i hi)
    · simpa [List.length_append,Nat.add_assoc] using hTailStack
    · intro i h0 h6 h7 h8 h9 h13
      exact (hTailKeep i h0 h6 h7 h8 h9 h13).trans (hKeep i h0 h6 h7 h8 h9 h13)
    · intro addr hd hs
      rw [List.length_append] at hs
      change addr < stack ∨ stack+(emission.length+(releaseSuccessors u rest nextDegree).2.length) ≤ addr at hs
      exact (hTailFrame addr hd (by omega)).trans (hMidFrame addr hd (by omega))
    · simp [hTail]
      omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
