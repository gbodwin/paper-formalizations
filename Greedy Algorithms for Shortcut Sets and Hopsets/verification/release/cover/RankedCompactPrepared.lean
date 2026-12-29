import MaterializeAndSortDag
import GreedyShortcuts.ChainCoverPrepareInput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open MinCostFlow.DynSpanner.Program MinCostFlow.Spanner

/-- The bounded view of the compact original endpoint tape. -/
def compactBoundedRows (radix : ℕ) (records : List (ℕ × ℕ))
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) :
    List (Fin (sortedLabels records).length × Fin (sortedLabels records).length) :=
  (indexPairs (sortedLabels records) (decodedKeys radix records)).pmap
    (fun e he => (⟨e.1,he.1⟩,⟨e.2,he.2⟩)) (fun _ he => indexedKeys_in_bounds hRange he)

theorem compactBoundedRows_values {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) :
    topologicalPairs (compactBoundedRows radix records hRange) =
      indexPairs (sortedLabels records) (decodedKeys radix records) := by
  unfold compactBoundedRows topologicalPairs
  rw [List.map_pmap]
  change (indexPairs (sortedLabels records) (decodedKeys radix records)).pmap (fun e _ => id e) _ = _
  rw [List.pmap_eq_map,List.map_id]

theorem compactLabelCount_le (records : List (ℕ × ℕ)) :
    (sortedLabels records).length ≤ 2*(strictRecords records).length := by
  let S := (endpointWords (strictRecords records)).toFinset
  have hSet : (endpointWords (keepStrict records)).toFinset = S := by
    ext v
    simp [S,endpointWords,keepStrict_mem]
  rw [sortedLabels,hSet,vertsOf_length,← endpointWords_length]
  exact List.toFinset_card_le _

theorem compactBoundedRows_count {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) :
    (compactBoundedRows radix records hRange).length = (strictRecords records).length := by
  have hDecodeNodup : (decodedKeys radix records).Nodup := by
    apply List.Nodup.of_map (f := compactEdgeKey radix)
    rw [decodedKeys,List.map_map]
    have hDecode : compactEdgeKey radix ∘ (fun x => (x/radix,x%radix)) = id := by
      funext x
      change (x/radix)*radix+x%radix = x
      rw [Nat.mul_comm,Nat.div_add_mod]
    rw [hDecode,List.map_id]
    exact vertsOf_nodup _
  have hSet : (decodedKeys radix records).toFinset = (strictRecords records).toFinset := by
    ext e
    exact List.mem_toFinset.trans ((sortedKeys_decoded radix records hRange e).trans List.mem_toFinset.symm)
  have hCard := congrArg Finset.card hSet
  rw [List.toFinset_card_of_nodup hDecodeNodup,List.toFinset_card_of_nodup (strictRecords_nodup records)] at hCard
  simpa only [compactBoundedRows,List.length_pmap,indexPairs,List.length_map] using hCard

private theorem labelAt_injective (records : List (ℕ × ℕ)) :
    Function.Injective (fun v : Fin (sortedLabels records).length => (sortedLabels records).getD v.val 0) := by
  intro a b hab
  have hNodup : (sortedLabels records).Nodup := vertsOf_nodup _
  have ha := a.isLt
  have hb := b.isLt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,
    Option.getD_some] at hab
  exact Fin.ext (hNodup.getElem_inj_iff.mp hab)

/-- The inverse of the emitted order keeps the topological index and the
original compact index distinct. -/
def topologicalRankEquiv {n : ℕ} (order : List (Fin n))
    (hNodup : order.Nodup) (hLen : order.length = n) (hFull : ∀ u, u ∈ order) : Fin n ≃ Fin n where
  toFun u := ⟨order.idxOf u,by have := List.idxOf_lt_length_of_mem (hFull u); omega⟩
  invFun j := order[j.val]'(by rw [hLen]; exact j.isLt)
  left_inv u := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hFull u))
  right_inv j := Fin.ext (hNodup.idxOf_getElem j.val (by rw [hLen]; exact j.isLt))

theorem topologicalRankEquiv_lt {n : ℕ} (order : List (Fin n)) (hNodup : order.Nodup)
    (hLen : order.length = n) (hFull : ∀ u, u ∈ order) (rows : List (Fin n × Fin n))
    (hForward : order.Pairwise (fun u v => (v,u) ∉ rows)) (hNoLoop : ∀ v, (v,v) ∉ rows)
    {u v : Fin n} (hEdge : (u,v) ∈ rows) :
    topologicalRankEquiv order hNodup hLen hFull u < topologicalRankEquiv order hNodup hLen hFull v := by
  let rank := topologicalRankEquiv order hNodup hLen hFull
  change rank u < rank v
  have hne : u ≠ v := by
    intro he
    subst v
    exact hNoLoop u hEdge
  by_contra hab
  have hlt : order.idxOf v < order.idxOf u := by
    change ¬order.idxOf u < order.idxOf v at hab
    have hEq : order.idxOf v ≠ order.idxOf u := by
      intro e
      exact hne ((rank.injective (Fin.ext e)).symm)
    omega
  have h := hForward.rel_getElem_of_lt (List.idxOf_lt_length_of_mem (hFull v))
    (List.idxOf_lt_length_of_mem (hFull u)) hlt
  simp only [List.getElem_idxOf] at h
  exact h hEdge

private def permutedLabels (labels : List ℕ) (rank : Fin labels.length ≃ Fin labels.length) : Array ℕ :=
  Array.ofFn (fun j : Fin labels.length => labels.getD (rank.symm j).val 0)

private theorem permutedLabels_size (labels : List ℕ) (rank : Fin labels.length ≃ Fin labels.length) :
    (permutedLabels labels rank).size = labels.length := by simp [permutedLabels]

/-- Associate the machine's sorted original labels with the computed
topological order without changing the order of edge records. -/
def preparedFromCompact (labels : List ℕ) (rank : Fin labels.length ≃ Fin labels.length)
    (rows : List (Fin labels.length × Fin labels.length)) : Prepared :=
  ⟨permutedLabels labels rank,rows.map (fun e =>
    (Fin.cast (permutedLabels_size labels rank).symm (rank e.1),
      Fin.cast (permutedLabels_size labels rank).symm (rank e.2)))⟩

theorem preparedFromCompact_size (labels : List ℕ) (rank : Fin labels.length ≃ Fin labels.length)
    (rows : List (Fin labels.length × Fin labels.length)) :
    (preparedFromCompact labels rank rows).labels.size = labels.length :=
  permutedLabels_size labels rank

theorem preparedFromCompact_edges (labels : List ℕ) (rank : Fin labels.length ≃ Fin labels.length)
    (rows : List (Fin labels.length × Fin labels.length)) :
    (preparedFromCompact labels rank rows).edges = rows.map (fun e =>
      (Fin.cast (preparedFromCompact_size labels rank rows).symm (rank e.1),
        Fin.cast (preparedFromCompact_size labels rank rows).symm (rank e.2))) := rfl

theorem preparedFromCompact_label (labels : List ℕ) (rank : Fin labels.length ≃ Fin labels.length)
    (rows : List (Fin labels.length × Fin labels.length)) (u : Fin labels.length) :
    (preparedFromCompact labels rank rows).label (Fin.cast (preparedFromCompact_size labels rank rows).symm (rank u)) =
      labels.getD u.val 0 := by
  change (Array.ofFn (fun i : Fin labels.length => labels.getD (rank.symm i).val 0))[(rank u).val]'(by simp) = _
  rw [Array.getElem_ofFn]
  change labels.getD (rank.symm (rank u)).val 0 = labels.getD u.val 0
  rw [rank.symm_apply_apply]

theorem compactBoundedRows_loopless {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix)
    (u : Fin (sortedLabels records).length) :
    (u,u) ∉ compactBoundedRows radix records hRange := by
  intro h
  have hNat : (u.val,u.val) ∈ topologicalPairs (compactBoundedRows radix records hRange) :=
    List.mem_map.mpr ⟨(u,u),h,rfl⟩
  rw [compactBoundedRows_values] at hNat
  have hDecoded := indexedKeys_roundTrip hRange
  have hLoop : ((sortedLabels records).getD u.val 0,(sortedLabels records).getD u.val 0) ∈
      decodedKeys radix records := hDecoded ▸ List.mem_map.mpr ⟨_,hNat,rfl⟩
  have hs := (sortedKeys_decoded radix records hRange _).mp hLoop
  exact ((strictRecords_mem records _).mp hs).2 rfl

/-- The particular chronological order emitted by the machine makes a
valid Prepared input for the existing optimal-cover correctness proof. -/
theorem preparedFromCompact_matches {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix)
    (rank : Fin (sortedLabels records).length ≃ Fin (sortedLabels records).length)
    (hForward : ∀ u v, (u,v) ∈ compactBoundedRows radix records hRange → rank u < rank v) :
    (preparedFromCompact (sortedLabels records) rank (compactBoundedRows radix records hRange)).Matches records := by
  let labels := sortedLabels records
  let rows := compactBoundedRows radix records hRange
  let p := preparedFromCompact labels rank rows
  let castIndex := finCongr (preparedFromCompact_size labels rank rows).symm
  let f := rank.trans castIndex
  have hf u : p.label (f u) = labels.getD u.val 0 := preparedFromCompact_label labels rank rows u
  have hEdges : p.edges = rows.map (fun e => (f e.1,f e.2)) := rfl
  have hDecode : (rows.map fun e => (labels.getD e.1.val 0,labels.getD e.2.val 0)) =
      decodedKeys radix records := by
    have h := indexedKeys_roundTrip hRange
    dsimp only at h
    rw [← compactBoundedRows_values hRange] at h
    simpa only [topologicalPairs,List.map_map,Function.comp_def,rows,labels] using h
  have hPairInjective :
      Function.Injective (fun e : Fin labels.length × Fin labels.length =>
        (labels.getD e.1.val 0,labels.getD e.2.val 0)) := by
    intro a b h
    exact Prod.ext (labelAt_injective records (congrArg Prod.fst h)) (labelAt_injective records (congrArg Prod.snd h))
  have hPairIn u v : (f u,f v) ∈ p.edges ↔ (u,v) ∈ rows := by
    rw [hEdges,List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,h,he⟩
      exact f.injective (congrArg Prod.fst he) ▸ f.injective (congrArg Prod.snd he) ▸ h
    · exact fun h => ⟨(u,v),h,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro u v h
    obtain ⟨a,rfl⟩ := f.surjective u
    obtain ⟨b,rfl⟩ := f.surjective v
    rw [hf,hf] at h
    exact congrArg f (labelAt_injective records h)
  · intro v
    have hMem : (∃ i, p.label i = v) ↔ v ∈ labels := by
      constructor
      · rintro ⟨i,h⟩
        obtain ⟨u,rfl⟩ := f.surjective i
        rw [hf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u.isLt,Option.getD_some] at h
        exact h ▸ List.getElem_mem u.isLt
      · intro hv
        obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
        refine ⟨f ⟨i,hi⟩,?_⟩
        rw [hf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
        exact he
    rw [hMem,sortedLabels_mem]
    constructor
    · rintro ⟨e,he,h⟩
      obtain ⟨hr,hs⟩ := (strictRecords_mem records e).mp he
      exact ⟨e,hr,hs,h⟩
    · rintro ⟨e,hr,hs,h⟩
      exact ⟨e,(strictRecords_mem records e).mpr ⟨hr,hs⟩,h⟩
  · intro u v
    obtain ⟨a,rfl⟩ := f.surjective u
    obtain ⟨b,rfl⟩ := f.surjective v
    change (f a,f b) ∈ p.edges ↔ _
    rw [hPairIn,hf,hf,← strictRecords_mem,← sortedKeys_decoded radix records hRange]
    change (a,b) ∈ rows ↔ (labels.getD a.val 0,labels.getD b.val 0) ∈ decodedKeys radix records
    rw [← hDecode,List.mem_map]
    constructor
    · exact fun h => ⟨(a,b),h,rfl⟩
    · rintro ⟨e,he,h⟩
      have hEqual : e = (a,b) := @hPairInjective e (a,b) h
      exact hEqual ▸ he
  · rw [hEdges]
    have hNo : rows.Nodup := by
      apply List.Nodup.of_map (f := fun e => (e.1.val,e.2.val))
      change (topologicalPairs rows).Nodup
      rw [show topologicalPairs rows = indexPairs labels (decodedKeys radix records) from compactBoundedRows_values hRange]
      exact indexedKeys_nodup hRange
    exact hNo.map (fun a b h => Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h)))
  · intro u v h
    obtain ⟨a,rfl⟩ := f.surjective u
    obtain ⟨b,rfl⟩ := f.surjective v
    change (f a,f b) ∈ p.edges at h
    exact hForward a b ((hPairIn a b).mp h)
  · rw [preparedFromCompact_size]
    exact compactLabelCount_le records

end GreedyShortcuts.ChainCoverFlow.SparseInput
