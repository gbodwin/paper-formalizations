import PreparedCoverHost

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec

def endpointWords (records : List (ℕ × ℕ)) : List ℕ :=
  records.flatMap fun (u,v) => [u,v]

@[simp] theorem endpointWords_length (records : List (ℕ × ℕ)) :
    (endpointWords records).length = 2*records.length := by
  induction records with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨u,v⟩ := row
    simp only [endpointWords,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

def keepStrict (records : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  records.filter fun (u,v) => u ≠ v

/-- A scalar key enables the verified scalar sort to order endpoint pairs. -/
def compactEdgeKey (radix : ℕ) (e : ℕ × ℕ) : ℕ := e.1*radix+e.2

theorem compactEdgeKey_lt {radix : ℕ} {e : ℕ × ℕ} (h : e.1 < radix ∧ e.2 < radix) :
    compactEdgeKey radix e < radix^2 := by
  calc
    compactEdgeKey radix e < (e.1+1)*radix := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left h.2 _
    _ ≤ radix^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h.1

theorem compactEdgeKey_quot_rem {radix : ℕ} {e : ℕ × ℕ} (h : e.2 < radix) :
    (compactEdgeKey radix e / radix, compactEdgeKey radix e % radix) = e := by
  obtain ⟨u,v⟩ := e
  change v < radix at h
  have hPos : 0 < radix := Nat.zero_lt_of_lt h
  change ((u*radix+v)/radix,(u*radix+v)%radix) = (u,v)
  rw [Nat.mul_add_mod_of_lt h,Nat.mul_comm u radix,Nat.mul_add_div hPos,Nat.div_eq_of_lt h,Nat.add_zero]

private def advanceReg (reg amount : ℕ) : Stmt :=
  .assign reg (.bin .add (.reg reg) (.const amount))

private def collectLoad : Stmt :=
  .seq (.assign 5 (.load (.reg 0))) (.assign 6 (.load (.bin .add (.reg 0) (.const 1))))

private def collectEmit : Stmt :=
  .seq (.store (.reg 2) (.bin .add (.bin .mul (.reg 5) (.reg 4)) (.reg 6)))
    (.seq (.store (.reg 3) (.reg 5))
      (.seq (.store (.bin .add (.reg 3) (.const 1)) (.reg 6))
        (.seq (advanceReg 2 1) (advanceReg 3 2))))

private def collectAdvance : Stmt :=
  .seq (advanceReg 0 2) (.assign 1 (.bin .sub (.reg 1) (.const 1)))

private def collectRow : Stmt :=
  .seq collectLoad
    (.seq (.cond (.bin .eq (.reg 5) (.reg 6)) .nop collectEmit) collectAdvance)

/-- Read one two-word record at a time, discard loops, and emit the keys
and the endpoint words in separate consecutive scratch arrays. -/
def collectCompactInput : Stmt := .loop (.reg 1) collectRow

private theorem collectLoad_runs {w src u v : ℕ} {host : Program} {bits : ℕ → Bool}
    {st : State} (hs : st.regs 0 = src) (h₀ : st.mem src = u) (h₁ : st.mem (src+1) = v)
    (hFit : src+1 < 2^w) :
    let after := {st with regs := Function.update (Function.update st.regs 5 u) 6 v}
    Runs w host bits collectLoad st .normal after 9 := by
  have hOne : 1 < 2^w := by omega
  refine ⟨2,?_⟩
  simp [collectLoad,exec,Expr.eval,Expr.size,BinOp.eval,hs,h₀,h₁,hFit,hOne]

private theorem collectEmit_runs {w keys verts radix u v : ℕ} {host : Program} {bits : ℕ → Bool}
    {st : State} (hk : st.regs 2 = keys) (ht : st.regs 3 = verts) (hr : st.regs 4 = radix)
    (hu : st.regs 5 = u) (hv : st.regs 6 = v) (hBound : u < radix ∧ v < radix)
    (hRadix : radix^2 ≤ 2^w) (hKeys : keys+1 ≤ verts) (hRoom : verts+2 < 2^w) :
    let key := compactEdgeKey radix (u,v)
    let mem := Function.update (Function.update (Function.update st.mem keys key) verts u) (verts+1) v
    let after := {st with mem := mem, regs := Function.update (Function.update st.regs 2 (keys+1)) 3 (verts+2)}
    Runs w host bits collectEmit st .normal after 27 := by
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hV : verts+1 < 2^w := by omega
  have hKey := (compactEdgeKey_lt (e := (u,v)) hBound).trans_le hRadix
  change u*radix+v < 2^w at hKey
  have hMul : u*radix < 2^w := by omega
  have hK : keys+1 < 2^w := by omega
  refine ⟨5,?_⟩
  simp [collectEmit,advanceReg,exec,Expr.eval,Expr.size,BinOp.eval,hk,ht,hr,hu,hv,hOne,hTwo,
    hV,hMul,hKey,hK,hRoom,compactEdgeKey]

private theorem collectAdvance_runs {w src count : ℕ} {host : Program} {bits : ℕ → Bool}
    {st : State} (hs : st.regs 0 = src) (hc : st.regs 1 = count+1) (hFit : src+2 < 2^w)
    (hCount : count < 2^w) :
    let after := {st with regs := Function.update (Function.update st.regs 0 (src+2)) 1 count}
    Runs w host bits collectAdvance st .normal after 9 := by
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  refine ⟨2,?_⟩
  simp [collectAdvance,advanceReg,exec,Expr.eval,Expr.size,BinOp.eval,hs,hc,hFit,hOne,hTwo,hCount]

private theorem collect_branch {w src count keys verts radix u v : ℕ} {host : Program} {bits : ℕ → Bool}
    {st : State} (hs : st.regs 0 = src) (hc : st.regs 1 = count+1)
    (hk : st.regs 2 = keys) (ht : st.regs 3 = verts) (hr : st.regs 4 = radix)
    (hx : st.mem src = u) (hy : st.mem (src+1) = v) (hBound : u < radix ∧ v < radix)
    (hRadix : radix^2 ≤ 2^w) (hSrc : src+2 < 2^w) (hCount : count < 2^w)
    (hKeys : keys+1 ≤ verts) (hRoom : verts+2 < 2^w) :
    let keep := if u=v then 0 else 1
    let mem := if u=v then st.mem else Function.update
      (Function.update (Function.update st.mem keys (compactEdgeKey radix (u,v))) verts u) (verts+1) v
    ∃ after cost, Runs w host bits collectRow st .normal after cost ∧ after.mem = mem ∧
      after.pos = st.pos ∧ after.regs 0 = src+2 ∧ after.regs 1 = count ∧
      after.regs 2 = keys+keep ∧ after.regs 3 = verts+2*keep ∧ after.regs 4 = radix ∧
      (∀ i, 7 ≤ i → after.regs i = st.regs i) ∧ cost ≤ 51 := by
  let loaded := {st with regs := Function.update (Function.update st.regs 5 u) 6 v}
  have hLoaded : Runs w host bits collectLoad st .normal loaded 9 :=
    collectLoad_runs hs hx hy (by omega)
  let branch : Stmt := .cond (.bin .eq (.reg 5) (.reg 6)) .nop collectEmit
  have hFinish {mid : State} {work : ℕ} (hmid : Runs w host bits branch loaded .normal mid work)
      (h0 : mid.regs 0 = src) (h1 : mid.regs 1 = count+1) :
      Runs w host bits collectRow st .normal
        {mid with regs := Function.update (Function.update mid.regs 0 (src+2)) 1 count} (work+20) := by
    have hTail := collectAdvance_runs (host := host) (bits := bits) h0 h1 hSrc hCount
    exact runs_seq_iff.mpr (Or.inr ⟨loaded,9,work+10,hLoaded,
      runs_seq_iff.mpr (Or.inr ⟨mid,work,9,hmid,hTail,by omega⟩),by omega⟩)
  by_cases he : u=v
  · have hSkip : Runs w host bits branch loaded .normal loaded 5 := by
      have hw : w ≠ 0 := by intro h; rw [h,pow_zero] at hRoom; omega
      refine ⟨2,?_⟩
      simp [branch,loaded,exec,Expr.eval,Expr.size,BinOp.eval,he,hw]
    refine ⟨_,25,hFinish hSkip (by simp [loaded,hs]) (by simp [loaded,hc]),by simp [loaded,he],rfl,
      ?_,?_,?_,?_,?_,?_,by omega⟩
    all_goals try simp [loaded,he,hk,ht,hr]
    intro i hi
    simp [show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega]
  · let mem := Function.update (Function.update (Function.update st.mem keys
      (compactEdgeKey radix (u,v))) verts u) (verts+1) v
    let emitted : State := ⟨mem,Function.update (Function.update loaded.regs 2 (keys+1)) 3 (verts+2),loaded.pos⟩
    have hEmit : Runs w host bits collectEmit loaded .normal emitted 27 :=
      collectEmit_runs (by simp [loaded,hk]) (by simp [loaded,ht]) (by simp [loaded,hr])
        (by simp [loaded]) (by simp [loaded]) hBound hRadix hKeys hRoom
    have hBranch : Runs w host bits branch loaded .normal emitted 31 := by
      obtain ⟨fuel,hFuel⟩ := hEmit
      refine ⟨fuel+1,?_⟩
      simp [branch,exec,Expr.eval,Expr.size,BinOp.eval,loaded,he,hFuel]
    refine ⟨_,51,hFinish hBranch (by simp [emitted,loaded,hs]) (by simp [emitted,loaded,hc]),?_,rfl,
      ?_,?_,?_,?_,?_,?_,by omega⟩
    all_goals try simp [emitted,loaded,mem,he,hr]
    intro i hi
    simp [show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show i ≠ 3 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega]

private theorem keepStrict_cons (u v : ℕ) (records : List (ℕ × ℕ)) :
    keepStrict ((u,v)::records) = if u = v then keepStrict records else (u,v)::keepStrict records := by
  by_cases h : u=v <;> simp [keepStrict,h]

theorem keepStrict_length_le (records : List (ℕ × ℕ)) : (keepStrict records).length ≤ records.length :=
  List.length_filter_le _ _

/-- A linear scan of the actual input memory materializes strict edge
keys and their endpoints. Duplicate records retain their place until sorting. -/
theorem collectCompactInput_runs {w radix : ℕ} {host : Program} {bits : ℕ → Bool}
    (records : List (ℕ × ℕ)) {st : State} {src keys verts : ℕ}
    (hs : st.regs 0 = src) (hn : st.regs 1 = records.length)
    (hk : st.regs 2 = keys) (ht : st.regs 3 = verts) (hr : st.regs 4 = radix)
    (hInput : ListAt st.mem src (endpointWords records))
    (hLabels : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) (hRadix : radix^2 ≤ 2^w)
    (hSource : src+2*records.length ≤ keys) (hKeys : keys+records.length ≤ verts)
    (hRoom : verts+2*records.length < 2^w) :
    let kept := keepStrict records
    ∃ finish cost, Runs w host bits collectCompactInput st .normal finish cost ∧
      ListAt finish.mem keys (kept.map (compactEdgeKey radix)) ∧
      ListAt finish.mem verts (endpointWords kept) ∧
      (∀ i, (i < keys ∨ keys+kept.length ≤ i) → (i < verts ∨ verts+2*kept.length ≤ i) →
        finish.mem i = st.mem i) ∧ finish.pos = st.pos ∧
      finish.regs 2 = keys+kept.length ∧ finish.regs 3 = verts+2*kept.length ∧
      (∀ i, 7 ≤ i → finish.regs i = st.regs i) ∧
      cost ≤ 53*records.length+2 := by
  induction records generalizing st src keys verts with
  | nil =>
    refine ⟨st,2,?_,listAt_nil _ _,listAt_nil _ _,fun _ _ _ => rfl,rfl,?_,?_,fun _ _ => rfl,by omega⟩
    · exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hn,rfl,rfl,rfl⟩)
    · exact hk
    · exact ht
  | cons row rest ih =>
    obtain ⟨u,v⟩ := row
    let used : ℕ := if u=v then 0 else 1
    have hu : used ≤ 1 := by dsimp [used]; split <;> omega
    have hLen : (keepStrict ((u,v)::rest)).length = (keepStrict rest).length+used := by
      rw [keepStrict_cons]
      by_cases h : u=v <;> simp [h,used]
    have hRestLen := keepStrict_length_le rest
    simp only [List.length_cons] at hn hSource hKeys hRoom
    change ListAt st.mem src ([u,v]++endpointWords rest) at hInput
    obtain ⟨hPair,hRest⟩ := listAt_append.mp hInput
    have hx : st.mem src = u := (listAt_cons.mp hPair).1
    have hy : st.mem (src+1) = v := listAt_singleton.mp (listAt_cons.mp hPair).2
    have hBound := hLabels (u,v) List.mem_cons_self
    obtain ⟨mid,work,hStep,hMem,hPos,hS,hN,hK,hV,hR,hSaved,hWork⟩ :=
      collect_branch hs hn hk ht hr hx hy hBound hRadix (by omega) (by omega) (by omega) (by omega)
    change mid.regs 2 = keys+used at hK
    change mid.regs 3 = verts+2*used at hV
    have hStepFrame (a : ℕ) (h₁ : a < keys ∨ keys+used ≤ a)
        (h₂ : a < verts ∨ verts+2*used ≤ a) : mid.mem a = st.mem a := by
      rw [hMem]
      by_cases h : u=v
      · simp [h]
      · simp only [used,h,ite_false] at h₁ h₂
        have hNotK : a ≠ keys := by omega
        have hNotV : a ≠ verts := by omega
        have hNotTail : a ≠ verts+1 := by omega
        simp [h,Function.update_of_ne hNotK,Function.update_of_ne hNotV,Function.update_of_ne hNotTail]
    have hRest' : ListAt mid.mem (src+2) (endpointWords rest) := by
      intro i hi
      rw [endpointWords_length] at hi
      have hl : src+2+i < keys := by omega
      exact (hStepFrame _ (Or.inl hl) (Or.inl (hl.trans_le (by omega)))).trans
        (hRest i (by rw [endpointWords_length]; exact hi))
    obtain ⟨finish,cost,hRun,hKeysAt,hVertsAt,hFrame,hFinishPos,hFinishK,hFinishV,hSaved',hCost⟩ :=
      ih hS hN hK hV hR hRest' (fun e h => hLabels e (List.mem_cons_of_mem _ h))
        (by omega) (by omega) (by omega)
    refine ⟨finish,work+cost+2,?_,?_,?_,?_,hFinishPos.trans hPos,?_,?_,
      fun i hi => (hSaved' i hi).trans (hSaved i hi),?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨rest.length+1,mid,work,cost,
        by simp [Expr.eval,hn],by simp,hStep,hRun,by simp [Expr.size]; omega⟩))
    · rw [keepStrict_cons]
      by_cases h : u=v
      · simpa [h,used] using hKeysAt
      · simp only [h,ite_false,List.map_cons]
        refine listAt_cons.mpr ⟨?_,?_⟩
        · have hFrame' := hFrame keys (Or.inl (by simp [used,h])) (Or.inl (by omega))
          exact hFrame'.trans (by rw [hMem]; simp only [h,ite_false,
            Function.update_of_ne (show keys ≠ verts+1 by omega),
            Function.update_of_ne (show keys ≠ verts by omega),Function.update_self])
        · simpa [used,h] using hKeysAt
    · rw [keepStrict_cons]
      by_cases h : u=v
      · simpa [h,used] using hVertsAt
      · simp only [h,ite_false,endpointWords,List.flatMap_cons]
        apply listAt_append.mpr
        constructor
        · apply listAt_cons.mpr
          constructor
          · have hFrame' := hFrame verts (Or.inr (by omega)) (Or.inl (by simp [used,h]))
            exact hFrame'.trans (by rw [hMem]; simp only [h,ite_false,
              Function.update_of_ne (show verts ≠ verts+1 by omega),Function.update_self])
          · apply listAt_singleton.mpr
            have hFrame' := hFrame (verts+1) (Or.inr (by omega)) (Or.inl (by simp [used,h]))
            exact hFrame'.trans (by rw [hMem]; simp [h])
        · simpa [used,h,endpointWords] using hVertsAt
    · intro a ha₁ ha₂
      rw [hLen] at ha₁ ha₂
      exact (hFrame a (by omega) (by omega)).trans (hStepFrame a (by omega) (by omega))
    · rw [hLen]
      exact hFinishK.trans (by omega)
    · rw [hLen]
      exact hFinishV.trans (by omega)
    · change work+cost+2 ≤ 53*(rest.length+1)+2
      omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
