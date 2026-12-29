import RelabelCompactKeys

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.DynSpanner.Program MinCostFlow.Spanner

def decodedKeys (radix : ℕ) (records : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (sortedKeys radix records).map (fun key => (key/radix,key%radix))

private theorem decodedKeys_encode (radix : ℕ) (records : List (ℕ × ℕ)) :
    (decodedKeys radix records).map (compactEdgeKey radix) = sortedKeys radix records := by
  unfold decodedKeys
  rw [List.map_map]
  have hDecode : compactEdgeKey radix ∘ (fun x => (x/radix,x%radix)) = id := by
    funext x
    change (x/radix)*radix+x%radix = x
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hDecode,List.map_id]

private theorem sortedLabels_order (records : List (ℕ × ℕ)) :
    (sortedLabels records).Pairwise (· < ·) := by
  unfold sortedLabels vertsOf
  exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
    (fun h => lt_of_le_of_ne h.1 h.2)

private theorem sortedLabels_length (records : List (ℕ × ℕ)) :
    (sortedLabels records).length ≤ 2*(keepStrict records).length := by
  rw [sortedLabels,vertsOf_length,← endpointWords_length]
  exact List.toFinset_card_le _

private theorem sortedKeys_length (radix : ℕ) (records : List (ℕ × ℕ)) :
    (sortedKeys radix records).length ≤ (keepStrict records).length := by
  rw [sortedKeys,vertsOf_length,← List.length_map (f := compactEdgeKey radix)]
  exact List.toFinset_card_le _

private theorem decodedKeys_label_membership {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) {e : ℕ × ℕ}
    (he : e ∈ decodedKeys radix records) :
    e.1 ∈ sortedLabels records ∧ e.2 ∈ sortedLabels records ∧ e.2 < radix := by
  have hs := (sortedKeys_decoded radix records hRange e).mp he
  exact ⟨(sortedLabels_mem records e.1).mpr ⟨e,hs,Or.inl rfl⟩,
    (sortedLabels_mem records e.2).mpr ⟨e,hs,Or.inr rfl⟩,
    (hRange e ((strictRecords_mem records e).mp hs).1).2⟩

/-- The compact endpoints are actual positions in the array of original labels. -/
theorem indexedKeys_in_bounds {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) {e : ℕ × ℕ}
    (he : e ∈ indexPairs (sortedLabels records) (decodedKeys radix records)) :
    e.1 < (sortedLabels records).length ∧ e.2 < (sortedLabels records).length := by
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp he
  obtain ⟨hx,hy,_⟩ := decodedKeys_label_membership hRange hrow
  exact ⟨List.idxOf_lt_length_iff.mpr hx,List.idxOf_lt_length_iff.mpr hy⟩

/-- Every strict raw edge occurs exactly once after translating endpoints. -/
theorem indexedKeys_nodup {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) :
    (indexPairs (sortedLabels records) (decodedKeys radix records)).Nodup := by
  have hDecoded : (decodedKeys radix records).Nodup := by
    apply List.Nodup.of_map (f := compactEdgeKey radix)
    rw [decodedKeys_encode]
    exact vertsOf_nodup _
  apply List.Nodup.map_on _ hDecoded
  intro x hx y hy h
  obtain ⟨hx₁,hx₂,_⟩ := decodedKeys_label_membership hRange hx
  obtain ⟨hy₁,hy₂,_⟩ := decodedKeys_label_membership hRange hy
  have hFirst := congrArg Prod.fst h
  have hSecond := congrArg Prod.snd h
  refine Prod.ext (Option.some.inj ?_) (Option.some.inj ?_)
  · rw [← List.getElem?_idxOf hx₁,← List.getElem?_idxOf hy₁]
    exact congrArg _ hFirst
  · rw [← List.getElem?_idxOf hx₂,← List.getElem?_idxOf hy₂]
    exact congrArg _ hSecond

private def initRelabel : Stmt :=
  .assign 4 (.bin .add (.reg 5) (.bin .mul (.const 2) (.reg 6))) ;;
  .assign 9 (.reg 4) ;;
  .assign 5 (.reg 7) ;;
  .assign 0 (.reg 3) ;;
  .assign 1 (.reg 8) ;;
  .assign 3 (.reg 13)

/-- The actual raw scan feeds two verified sorts and then an indexed-edge
writer. Both output counts come from the machine's deduplication calls. -/
def materializeCompactInput (translateBase rowProc : ℕ) : Stmt :=
  collectAndSortInput translateBase ;; initRelabel ;; relabelCompactKeys rowProc

theorem materializeCompactInput_runs {w radix sortBase translateBase opsBase rowProc src pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (space : CompactSortSpace) (records : List (ℕ × ℕ))
    (hSort : host.HasAt sortBase (sortProcs sortBase))
    (hTranslate : host.HasAt translateBase (gtProcs sortBase opsBase))
    (hRow : host.procs[rowProc]? = some (relabelCompactPair sortBase))
    (hBits : 16 ≤ 2^w) (hRadix : radix^2 ≤ 2^w)
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix)
    (hSpace : space.Fits records.length w) (hSource : src+2*records.length ≤ space.keysSource)
    (hRoom : space.labelsScratch+4*records.length < 2^w)
    (hInput : ListAt mem src (endpointWords records)) :
    let args := [src,records.length,space.keysSource,space.labelsSource,radix,0,0,
      space.keysDest,space.labelsDest,space.keysScratch,space.labelsScratch]
    let dest := space.labelsScratch+2*(keepStrict records).length
    let labels := sortedLabels records
    let rows := decodedKeys radix records
    ∃ finish work, Runs w host bits (materializeCompactInput translateBase rowProc) (startState args mem pos)
      .normal finish work ∧
      ListAt finish.mem space.labelsDest labels ∧
      ListAt finish.mem dest (endpointWords (indexPairs labels rows)) ∧
      finish.regs 7 = rows.length ∧ finish.regs 8 = labels.length ∧ finish.regs 9 = dest ∧
      (∀ i, i < space.keysSource ∨ space.labelsScratch+4*records.length ≤ i → finish.mem i = mem i) ∧
      work ≤ 149*records.length+840*records.length*(Nat.log 2 (2*records.length+1)+1)+313 := by
  let R := records.length
  let n := (keepStrict records).length
  let dest := space.labelsScratch+2*n
  let labels := sortedLabels records
  let rows := decodedKeys radix records
  let m := rows.length
  have hn : n ≤ R := keepStrict_length_le records
  have hLabelCount : labels.length ≤ 2*n := sortedLabels_length records
  have hKeyCount : (sortedKeys radix records).length ≤ n := sortedKeys_length radix records
  have hmEq : m = (sortedKeys radix records).length := List.length_map _
  have hm : m ≤ n := hmEq ▸ hKeyCount
  obtain ⟨sorted,sortWork,hRunSort,hKeys,hLabels,h2,h3,h13,h5,h6,h7,h8,hSortFrame,hSortWork⟩ :=
    collectAndSortInput_runs (w := w) (radix := radix) (bits := bits) (pos := pos) space records hSort hTranslate
      hBits hRadix hRange hSpace hSource hInput
  obtain ⟨hSourceK,hSourceL,hDestK,hDestL,hScratchK,hScratchL⟩ := hSpace
  have hLabelsBelow : space.labelsDest+labels.length ≤ dest := by omega
  have hKeysBelow : space.keysDest+m ≤ dest := by omega
  have hDest : dest+2*m < 2^w := by dsimp only [dest]; omega
  have hTwo : 2 < 2^w := by omega
  have hTwice : 2*n < 2^w := by omega
  have hDestFit : dest < 2^w := by omega
  let saved := Function.update (Function.update sorted.regs 4 dest) 9 dest
  let moved := Function.update (Function.update (Function.update saved 5 m) 0 space.labelsDest) 1 labels.length
  let ready := {sorted with regs := Function.update moved 3 radix}
  have hInit : Runs w host bits initRelabel sorted .normal ready 21 := by
    change sorted.regs 6 = n at h6
    rw [← hmEq] at h7
    change sorted.regs 8 = labels.length at h8
    refine ⟨6,?_⟩
    simp [initRelabel,exec,Expr.eval,Expr.size,BinOp.eval,h5,h6,h7,h8,h3,h13,
      hTwo,hTwice,← show dest = space.labelsScratch+2*n from rfl,hDestFit,ready,moved,saved]
  have hWords : ∀ v ∈ labels, v < 2^w := by
    intro v hv
    obtain ⟨e,he,hv'⟩ := (sortedLabels_mem records v).mp hv
    have hRangeE := hRange e ((strictRecords_mem records e).mp he).1
    have hBound : v < radix := hv'.elim (fun h => h ▸ hRangeE.1) (fun h => h ▸ hRangeE.2)
    have hRad : radix ≤ radix^2 := by
      rw [pow_two]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right radix (Nat.zero_lt_of_lt hBound)
    exact hBound.trans_le (hRad.trans hRadix)
  have hReadyKeys : ListAt ready.mem space.keysDest (rows.map (compactEdgeKey radix)) := by
    rw [show rows.map (compactEdgeKey radix) = sortedKeys radix records from decodedKeys_encode radix records]
    exact hKeys
  obtain ⟨finish,work,hRelabel,hRelabeled,hFrame,_,_,hRegs,hCost⟩ := relabelCompactKeys_runs
    (w := w) (bits := bits) (st := ready) (a := space.labelsDest) (src := space.keysDest) (dest := dest)
    labels rows hSort hRow hBits (sortedLabels_order records) hWords
    (fun _ he => decodedKeys_label_membership hRange he)
    (by simp [ready,moved,saved]) (by simp [ready,moved]) (by simp [ready,moved,saved,h2]) (by simp [ready])
    (by simp [ready,moved,saved]) (by simp [ready,moved,m]) hLabels hReadyKeys hLabelsBelow hKeysBelow hDest
  have hTail : Runs w host bits (.seq initRelabel (relabelCompactKeys rowProc)) sorted .normal finish (21+work+1) :=
    runs_seq_iff.mpr (Or.inr ⟨ready,21,work,hInit,hRelabel,rfl⟩)
  refine ⟨finish,sortWork+work+23,runs_seq_iff.mpr (Or.inr ⟨sorted,sortWork,21+work+1,hRunSort,hTail,by omega⟩),
    ?_,hRelabeled,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < labels.length at hi
    exact (hFrame _ (Or.inl (by omega))).trans (hLabels i hi)
  · have hUnchanged : ready.regs 7 = sorted.regs 7 := by simp [ready,moved,saved]
    exact (hRegs 7 (by decide)).trans (hUnchanged.trans (h7.trans hmEq.symm))
  · exact (hRegs 8 (by decide)).trans (by simp [ready,moved,saved,h8,labels])
  · exact (hRegs 9 (by decide)).trans (by simp [ready,moved,saved,dest,n])
  · intro i hi
    change i < space.keysSource ∨ space.labelsScratch+4*R ≤ i at hi
    have hEnd : dest+2*m ≤ space.labelsScratch+4*R := by dsimp only [dest]; omega
    have hBegin : space.keysSource ≤ dest := by dsimp only [dest]; omega
    exact (hFrame i (by change i < dest ∨ dest+2*m ≤ i; omega)).trans (hSortFrame i (by omega))
  · have hLog := Nat.log_mono_right (b := 2) (show labels.length+1 ≤ 2*R+1 by omega)
    have hEstimate : (90*(Nat.log 2 (labels.length+1)+1)+96)*m ≤
        (90*(Nat.log 2 (2*R+1)+1)+96)*R :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 90 (Nat.add_le_add_right hLog 1)) 96) (hm.trans hn)
    have hSum : 53*R+750*R*(Nat.log 2 (2*R+1)+1)+ (90*(Nat.log 2 (2*R+1)+1)+96)*R =
        149*R+840*R*(Nat.log 2 (2*R+1)+1) := by ring
    change sortWork ≤ 53*R+750*R*(Nat.log 2 (2*R+1)+1)+288 at hSortWork
    change work ≤ (90*(Nat.log 2 (labels.length+1)+1)+96)*m+2 at hCost
    change sortWork+work+23 ≤ 149*R+840*R*(Nat.log 2 (2*R+1)+1)+313
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
