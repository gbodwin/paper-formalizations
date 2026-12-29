import CollectCompactInput
import MinCostFlow.DynSpanner.Program.GraphTranslateProcs

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.DynSpanner.Program MinCostFlow.Spanner

theorem keepStrict_mem (records : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    e ∈ keepStrict records ↔ e ∈ strictRecords records := by
  rw [strictRecords_mem]
  simp [keepStrict]

def sortedKeys (radix : ℕ) (records : List (ℕ × ℕ)) : List ℕ :=
  vertsOf ((keepStrict records).map (compactEdgeKey radix)).toFinset

def sortedLabels (records : List (ℕ × ℕ)) : List ℕ :=
  vertsOf (endpointWords (keepStrict records)).toFinset

theorem sortedKeys_decoded (radix : ℕ) (records : List (ℕ × ℕ))
    (hLabels : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) (e : ℕ × ℕ) :
    e ∈ (sortedKeys radix records).map (fun key => (key/radix,key%radix)) ↔
      e ∈ strictRecords records := by
  simp only [sortedKeys,List.mem_map,mem_vertsOf,List.mem_toFinset]
  constructor
  · rintro ⟨_,⟨row,hr,rfl⟩,he⟩
    have hStrict := (keepStrict_mem records row).mp hr
    rw [compactEdgeKey_quot_rem (hLabels row ((strictRecords_mem records row).mp hStrict).1).2] at he
    exact he ▸ hStrict
  · intro he
    exact ⟨compactEdgeKey radix e,⟨e,(keepStrict_mem records e).mpr he,rfl⟩,
      compactEdgeKey_quot_rem (hLabels e ((strictRecords_mem records e).mp he).1).2⟩

theorem sortedLabels_mem (records : List (ℕ × ℕ)) (u : ℕ) :
    u ∈ sortedLabels records ↔ ∃ e ∈ strictRecords records, u = e.1 ∨ u = e.2 := by
  simp only [sortedLabels,mem_vertsOf,List.mem_toFinset,endpointWords,List.mem_flatMap]
  simp [keepStrict_mem]

/-- Distinct source, destination and scratch ranges for the scalar
sorts. The collector's buffers are the first two ranges. -/
structure CompactSortSpace where
  keysSource : ℕ
  labelsSource : ℕ
  keysDest : ℕ
  labelsDest : ℕ
  keysScratch : ℕ
  labelsScratch : ℕ

def CompactSortSpace.Fits (space : CompactSortSpace) (n w : ℕ) : Prop :=
  space.keysSource+n ≤ space.labelsSource ∧
  space.labelsSource+2*n ≤ space.keysDest ∧
  space.keysDest+n ≤ space.labelsDest ∧
  space.labelsDest+2*n ≤ space.keysScratch ∧
  space.keysScratch+n ≤ space.labelsScratch ∧ space.labelsScratch+2*n < 2^w

private def keySortArgs : List Expr := [.reg 0,.reg 6,.reg 2,.reg 4]

private def labelSortArgs : List Expr :=
  [.reg 1,.bin .mul (.reg 6) (.const 2),.reg 3,.reg 5]

/-- Sort and deduplicate the strict edge keys and the endpoint list
using the same placed scalar sorting library. -/
def sortCompactInput (translateBase : ℕ) : Stmt :=
  let f := translateBase+gtIdxSortDedup
  .seq (.call 7 f keySortArgs) (.call 8 f labelSortArgs)

theorem sortCompactInput_runs {w radix sortBase translateBase opsBase : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (space : CompactSortSpace) (records : List (ℕ × ℕ))
    (hSort : host.HasAt sortBase (sortProcs sortBase))
    (hTranslate : host.HasAt translateBase (gtProcs sortBase opsBase))
    (hBits : 16 ≤ 2^w) (hRadix : radix^2 ≤ 2^w)
    (hLabels : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix)
    (hSpace : space.Fits (keepStrict records).length w)
    (hA0 : st.regs 0 = space.keysSource) (hA1 : st.regs 1 = space.labelsSource)
    (hA2 : st.regs 2 = space.keysDest) (hA3 : st.regs 3 = space.labelsDest)
    (hA4 : st.regs 4 = space.keysScratch) (hA5 : st.regs 5 = space.labelsScratch)
    (hA6 : st.regs 6 = (keepStrict records).length)
    (hKeys : ListAt st.mem space.keysSource ((keepStrict records).map (compactEdgeKey radix)))
    (hVerts : ListAt st.mem space.labelsSource (endpointWords (keepStrict records))) :
    let kept := keepStrict records
    ∃ finish work, Runs w host bits (sortCompactInput translateBase) st .normal finish work ∧
      ListAt finish.mem space.keysDest (sortedKeys radix records) ∧
      ListAt finish.mem space.labelsDest (sortedLabels records) ∧
      finish.regs 7 = (sortedKeys radix records).length ∧ finish.regs 8 = (sortedLabels records).length ∧
      (∀ i, i ≠ 7 → i ≠ 8 → finish.regs i = st.regs i) ∧
      (∀ a, a < space.keysSource ∨ space.labelsScratch+2*kept.length ≤ a → finish.mem a = st.mem a) ∧
      work ≤ 750*kept.length*(Nat.log 2 (2*kept.length+1)+1)+253 := by
  let kept := keepStrict records
  let n := kept.length
  let keys := kept.map (compactEdgeKey radix)
  let labels := endpointWords kept
  have hLenK : keys.length = n := List.length_map _
  have hLenV : labels.length = 2*n := endpointWords_length _
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hSpace
  change space.keysSource+n ≤ space.labelsSource at h1
  change space.labelsSource+2*n ≤ space.keysDest at h2
  change space.keysDest+n ≤ space.labelsDest at h3
  change space.labelsDest+2*n ≤ space.keysScratch at h4
  change space.keysScratch+n ≤ space.labelsScratch at h5
  change space.labelsScratch+2*n < 2^w at h6
  have hEndpoint (e : ℕ × ℕ) (he : e ∈ kept) : e.1 < radix ∧ e.2 < radix :=
    hLabels e ((strictRecords_mem records e).mp ((keepStrict_mem records e).mp he)).1
  have hKeyWords : ∀ x ∈ keys, x < 2^w := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact (compactEdgeKey_lt (hEndpoint e he)).trans_le hRadix
  have hLabelWords : ∀ x ∈ labels, x < 2^w := by
    intro x hx
    obtain ⟨⟨u,v⟩,hm,hx⟩ := List.mem_flatMap.mp hx
    have hb := hEndpoint (u,v) hm
    change x ∈ [u,v] at hx
    have hBase : radix ≤ radix^2 := by
      have hR : 1 ≤ radix := Nat.zero_lt_of_lt hb.1
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left radix hR
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb.1.trans_le (hBase.trans hRadix)
    · exact ((List.mem_singleton.1 hx) ▸ hb.2).trans_le (hBase.trans hRadix)
  have hN : n < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  let C := gtSortDedupContract w keys keys.toFinset
  have hkWord : ∀ v ∈ [space.keysSource,n,space.keysDest,space.keysScratch], v < 2^w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro v hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hkPre : C.pre [space.keysSource,n,space.keysDest,space.keysScratch] st.mem := by
    refine ⟨space.keysSource,space.keysDest,space.keysScratch,by rw [hLenK],hBits,
      ?_,?_,?_,Or.inl ?_,Or.inl ?_,hKeys,hKeyWords,by simp⟩ <;> rw [hLenK] <;> omega
  obtain ⟨mid,stepK,countK,hRunK,hPostK,hR7,hRkeep,hWorkK⟩ :=
    runs_call_of_meetsContract (w := w) (r := 7) (st := st) (args := keySortArgs)
      (C := C) (gtSortDedup_meetsContract hTranslate hSort)
      (by simp [keySortArgs,evalArgs,Expr.eval,hA0,hA2,hA4,hA6,n,kept]) hkWord hkPre bits
  obtain ⟨x,y,z,heq,hCountK,hSortedK,hFrameK⟩ := hPostK
  rw [hLenK] at heq
  simp only [List.cons.injEq,and_true,true_and] at heq
  obtain ⟨rfl,rfl,rfl⟩ := heq
  have hLower (i : ℕ) (hi : i < labels.length) : mid.mem (space.labelsSource+i) = st.mem (space.labelsSource+i) := by
    rw [hLenV] at hi
    exact hFrameK _ (Or.inr (by rw [hLenK]; omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hLabelsMid : ListAt mid.mem space.labelsSource labels :=
    fun i hi => (hLower i hi).trans (hVerts i hi)
  let D := gtSortDedupContract w labels labels.toFinset
  have hvWord : ∀ v ∈ [space.labelsSource,2*n,space.labelsDest,space.labelsScratch], v < 2^w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro v hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hvPre : D.pre [space.labelsSource,2*n,space.labelsDest,space.labelsScratch] mid.mem := by
    refine ⟨space.labelsSource,space.labelsDest,space.labelsScratch,by rw [hLenV],hBits,
      ?_,?_,?_,Or.inl ?_,Or.inl ?_,hLabelsMid,hLabelWords,by simp⟩ <;> rw [hLenV] <;> omega
  have hDouble : 2*n < 2^w := by omega
  have hEval : evalArgs w mid labelSortArgs = some [space.labelsSource,2*n,space.labelsDest,space.labelsScratch] := by
    change st.regs 6 = n at hA6
    simp [labelSortArgs,evalArgs,Expr.eval,BinOp.eval,hTwo,Nat.mul_comm n 2,hDouble,
      hRkeep 1 (by decide),hRkeep 3 (by decide),hRkeep 5 (by decide),hRkeep 6 (by decide),hA1,hA3,hA5,hA6]
  obtain ⟨finish,stepV,countV,hRunV,hPostV,hR8,hKeepV,hWorkV⟩ :=
    runs_call_of_meetsContract (w := w) (r := 8) (st := mid) (args := labelSortArgs)
      (C := D) (gtSortDedup_meetsContract hTranslate hSort) hEval hvWord hvPre bits
  obtain ⟨x,y,z,heq,hCountV,hSortedV,hFrameV⟩ := hPostV
  rw [hLenV] at heq
  simp only [List.cons.injEq,and_true,true_and] at heq
  obtain ⟨rfl,rfl,rfl⟩ := heq
  refine ⟨finish,stepK+stepV+1,runs_seq_iff.mpr (Or.inr ⟨mid,_,_,hRunK,hRunV,rfl⟩),?_,hSortedV,
    (hKeepV 7 (by decide)).trans (hR7.trans hCountK),hR8.trans hCountV,
    fun i hi₁ hi₂ => (hKeepV i hi₂).trans (hRkeep i hi₁),?_,?_⟩
  · intro i hi
    have hMax : (sortedKeys radix records).length ≤ n := by
      change (vertsOf keys.toFinset).length ≤ n
      rw [vertsOf_length,← hLenK]
      exact List.toFinset_card_le keys
    have hAddr : space.keysDest+i < space.labelsDest := by omega
    exact (hFrameV _ (Or.inr (by rw [hLenV]; omega)) (Or.inl (by omega)) (Or.inl hAddr)).trans (hSortedK i hi)
  · intro a ha
    change a < space.keysSource ∨ space.labelsScratch+2*n ≤ a at ha
    have hMaxK : (vertsOf keys.toFinset).length ≤ n := by
      rw [vertsOf_length,← hLenK]
      exact List.toFinset_card_le keys
    have hMaxV : (vertsOf labels.toFinset).length ≤ 2*n := by
      rw [vertsOf_length,← hLenV]
      exact List.toFinset_card_le labels
    rw [hLenK] at hFrameK
    rw [hLenV] at hFrameV
    exact (hFrameV a (by omega) (by omega) (by omega)).trans (hFrameK a (by omega) (by omega) (by omega))
  · change stepK ≤ argsSize keySortArgs+(250*keys.length*(Nat.log 2 (keys.length+1)+1)+120)+1 at hWorkK
    change stepV ≤ argsSize labelSortArgs+(250*labels.length*(Nat.log 2 (labels.length+1)+1)+120)+1 at hWorkV
    rw [hLenK] at hWorkK
    rw [hLenV] at hWorkV
    change stepK+stepV+1 ≤ 750*n*(Nat.log 2 (2*n+1)+1)+253
    have hLog := Nat.log_mono_right (b := 2) (show n+1 ≤ 2*n+1 by omega)
    have hScale := Nat.mul_le_mul_left (250*n) (Nat.add_le_add_right hLog 1)
    have hSum : 250*n*(Nat.log 2 (2*n+1)+1)+250*(2*n)*(Nat.log 2 (2*n+1)+1) =
        750*n*(Nat.log 2 (2*n+1)+1) := by ring
    simp [keySortArgs,labelSortArgs,argsSize,Expr.size] at hWorkK hWorkV
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
