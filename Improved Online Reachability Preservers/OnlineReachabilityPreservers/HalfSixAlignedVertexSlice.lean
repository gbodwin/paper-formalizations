import OnlineReachabilityPreservers.HalfSixRowRankCompression

/-! Retain a vertex slice before applying the original degree width. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]

/-- Restrict each row without changing its ambient labels or arrival order. -/
def keepVertexSetInRows (paths : I → List V) (kept : Finset V) (i : I) : List V :=
  (paths i).filter fun v => decide (v ∈ kept)

omit [LinearOrder I] [Fintype I] in
theorem mem_keepVertexSetInRows_iff {paths : I → List V} {kept : Finset V} {i : I} {v : V} :
    v ∈ keepVertexSetInRows paths kept i ↔ v ∈ paths i ∧ v ∈ kept := by
  simp [keepVertexSetInRows]

/-- Deleting other labels does not change any arrival rank at a kept vertex. -/
theorem listVertexArrivalRank_keepVertexSet {paths : I → List V} {kept : Finset V}
    {v : V} (on : v ∈ kept) (i : I) :
    listVertexArrivalRank (keepVertexSetInRows paths kept) i v = listVertexArrivalRank paths i v := by
  have same : occurrences (fun j => (keepVertexSetInRows paths kept j).toFinset) v =
      occurrences (fun j => (paths j).toFinset) v := by
    ext j
    simp only [mem_occurrences,List.mem_toFinset,mem_keepVertexSetInRows_iff,on,and_true]
  simp only [listVertexArrivalRank,same]

/-- Vertex restriction only removes alignment and terminal intervals. -/
theorem halfSixAlignmentTerminalRankIntervals_keep_subset (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (kept : Finset V) (v : V) :
    halfSixAlignmentTerminalRankIntervals (keepVertexSetInRows paths kept) v ⊆
      halfSixAlignmentTerminalRankIntervals paths v := by
  classical
  intro rank member
  rcases mem_union.mp member with joined | backward
  · obtain ⟨pair,found,rfl⟩ := mem_image.mp joined
    obtain ⟨pairOn,vOn⟩ := mem_filter.mp found
    obtain ⟨early,large⟩ := (mem_filter.mp pairOn).2
    have sharedSubset : sharedRowLabels (keepVertexSetInRows paths kept) pair ⊆ sharedRowLabels paths pair := by
      intro u member
      obtain ⟨left,right⟩ := mem_inter.mp member
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr ((mem_keepVertexSetInRows_iff.mp (List.mem_toFinset.mp left)).1),
        List.mem_toFinset.mpr ((mem_keepVertexSetInRows_iff.mp (List.mem_toFinset.mp right)).1)⟩
    have allowed := (mem_keepVertexSetInRows_iff.mp (List.mem_toFinset.mp (mem_inter.mp vOn).1)).2
    rw [listVertexArrivalRank_keepVertexSet allowed,listVertexArrivalRank_keepVertexSet allowed]
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨pair,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,early,large.trans (card_le_card sharedSubset)⟩,sharedSubset vOn⟩,rfl⟩))
  · obtain ⟨pair,found,rfl⟩ := mem_image.mp backward
    obtain ⟨p,back,river,prefixRow⟩ := (mem_filter.mp found).2
    have allowed := (mem_keepVertexSetInRows_iff.mp p.outStep.1).2
    rw [listVertexArrivalRank_keepVertexSet allowed,listVertexArrivalRank_keepVertexSet allowed]
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨pair,
      mem_filter.mpr ⟨mem_univ _,HalfSixTerminalPattern.liftThroughSublists simple (fun _ => List.filter_sublist) p,back,river,prefixRow⟩,rfl⟩))

/-- Every label retains its upper bound on the interval charge after
restricting the family to a fixed set of vertices. -/
theorem halfSixAlignmentTerminalRankCharge_keep_le (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (kept : Finset V) (v : V) :
    (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals (keepVertexSetInRows paths kept) v, (ranks.2-ranks.1)) ≤
      ∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1) :=
  sum_le_sum_of_subset (halfSixAlignmentTerminalRankIntervals_keep_subset paths simple kept v)

/-- Some set of `k` labels has at least its share of the total
nonnegative incidence weight. -/
theorem exists_weighted_support_of_card {V : Type*} [Fintype V] [DecidableEq V] (weight : V → ℕ)
    {k : ℕ} (fit : k ≤ Fintype.card V) :
    ∃ kept : Finset V, kept.card = k ∧ k*(∑ v, weight v) ≤ Fintype.card V*(∑ v ∈ kept, weight v) := by
  let size := (univ : Finset V).powersetCard k
  have feasible : size.Nonempty := powersetCard_nonempty.mpr (by simpa using fit)
  obtain ⟨kept,on,maximal⟩ := exists_max_image size (fun selected => ∑ v ∈ selected, weight v) feasible
  have count : kept.card = k := (mem_powersetCard.mp on).2
  let omitted := univ \ kept
  have outside {x y : V} (chosen : x ∈ kept) (rest : y ∈ omitted) : weight y ≤ weight x := by
    have absent : y ∉ kept := (mem_sdiff.mp rest).2
    have absentErase : y ∉ kept.erase x := fun hit => absent (mem_of_mem_erase hit)
    let swapped := insert y (kept.erase x)
    have swappedCount : swapped.card = k := by
      rw [show swapped = insert y (kept.erase x) from rfl,card_insert_of_notMem absentErase,
        card_erase_of_mem chosen]
      have positive := card_pos.mpr (show kept.Nonempty from ⟨x,chosen⟩)
      omega
    have swappedOn : swapped ∈ size := mem_powersetCard.mpr ⟨subset_univ _,swappedCount⟩
    have best := maximal swapped swappedOn
    change (∑ v ∈ insert y (kept.erase x), weight v) ≤ ∑ v ∈ kept, weight v at best
    rw [sum_insert absentErase,← sum_erase_add kept weight chosen] at best
    omega
  have bound : kept.card*(∑ v ∈ omitted, weight v) ≤ omitted.card*(∑ v ∈ kept, weight v) := calc
    _ = ∑ x ∈ kept, ∑ y ∈ omitted, weight y := by simp [sum_const]
    _ ≤ ∑ x ∈ kept, ∑ y ∈ omitted, weight x := sum_le_sum fun _ chosen =>
      sum_le_sum fun _ rest => outside chosen rest
    _ = _ := by rw [sum_comm]; simp [sum_const]
  have total : (∑ v ∈ omitted, weight v)+(∑ v ∈ kept, weight v) = ∑ v, weight v :=
    sum_sdiff (subset_univ kept)
  have cards : omitted.card+kept.card = Fintype.card V := by
    rw [show omitted = univ \ kept from rfl,card_sdiff_of_subset (subset_univ kept),card_univ]
    omega
  refine ⟨kept,count,?_⟩
  rw [← count,← total,← cards,Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add_right bound _

/-- A weighted support of size `n/b` keeps at least one part in
`2b-1` of the total weight, provided `1 ≤ b ≤ n`. -/
theorem exists_sparse_weighted_support {V : Type*} [Fintype V] [DecidableEq V] (weight : V → ℕ)
    {b : ℕ} (positive : 0 < b) (large : b ≤ Fintype.card V) :
    ∃ kept : Finset V, kept.card = Fintype.card V/b ∧ (∑ v, weight v) ≤ (2*b-1)*(∑ v ∈ kept, weight v) := by
  let n := Fintype.card V
  obtain ⟨kept,count,share⟩ := exists_weighted_support_of_card weight (k := n/b) (Nat.div_le_self n b)
  refine ⟨kept,count,?_⟩
  have nPos : 0 < n := positive.trans_le large
  have floor : n ≤ (2*b-1)*(n/b) := by
    have h := Nat.mod_add_div n b
    have rem := Nat.mod_lt n positive
    have one : 1 ≤ n/b := Nat.div_pos large positive
    have enough := Nat.mul_le_mul_left (b-1) one
    rw [Nat.mul_one] at enough
    rw [show 2*b-1 = b+(b-1) by omega,Nat.add_mul]
    omega
  have scaled : n*(∑ v, weight v) ≤ n*((2*b-1)*(∑ v ∈ kept, weight v)) := calc
    _ ≤ ((2*b-1)*(n/b))*(∑ v, weight v) := Nat.mul_le_mul_right _ floor
    _ = (2*b-1)*((n/b)*(∑ v, weight v)) := Nat.mul_assoc ..
    _ ≤ (2*b-1)*(n*(∑ v ∈ kept, weight v)) := Nat.mul_le_mul_left _ share
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled nPos

/-- Keeping at most a third of the labels can retain one fifth of
the weight, including the smallest support sizes. -/
theorem exists_third_weighted_support {V : Type*} [Fintype V] [DecidableEq V] (weight : V → ℕ)
    (large : 3 ≤ Fintype.card V) :
    ∃ kept : Finset V, kept.card = Fintype.card V/3 ∧ (∑ v, weight v) ≤ 5*(∑ v ∈ kept, weight v) := by
  simpa only [Nat.reduceMul,Nat.reduceSub] using exists_sparse_weighted_support weight (by decide : 0 < 3) large

/-- Select a small, heavy vertex support without changing arrival order. -/
theorem exists_half_six_sparse_weighted_vertex_support {n r b : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (positive : 0 < b) (nLarge : b ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ kept : Finset (Fin n),
      let rows := keepVertexSetInRows paths kept
      kept.card = n/b ∧ (∀ i, (rows i).Sublist (paths i)) ∧ (∀ i, (rows i).Nodup) ∧
      M ≤ (2*b-1)*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M := by
  let M := ∑ i, (paths i).length
  let weight (v : Fin n) := (occurrences (fun i => (paths i).toFinset) v).card
  obtain ⟨kept,count,share⟩ := exists_sparse_weighted_support (b := b) weight positive (by simpa only [Fintype.card_fin] using nLarge)
  simp only [Fintype.card_fin] at count
  let rows := keepVertexSetInRows paths kept
  have sublist (i : Fin r) : (rows i).Sublist (paths i) := List.filter_sublist
  have rowSimple (i : Fin r) : (rows i).Nodup := (simple i).sublist (sublist i)
  let mass := ∑ i, (rows i).length
  have total : (∑ v, weight v) = M := by
    simpa only [weight,M,List.toFinset_card_of_nodup (simple _)] using
      sum_occurrences (fun i => (paths i).toFinset)
  have rankSupport (v : Fin n) : (occurrences (fun i => (rows i).toFinset) v).card =
      if v ∈ kept then weight v else 0 := by
    by_cases on : v ∈ kept
    · rw [ite_eq_left on]
      congr 1
      ext i
      simp only [rows,mem_occurrences,List.mem_toFinset,mem_keepVertexSetInRows_iff,on,and_true]
    · rw [ite_eq_right on]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hit
      exact on (mem_keepVertexSetInRows_iff.mp (List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (rows j).toFinset)).mp hit))).2
  have massEq : mass = ∑ v ∈ kept, weight v := by
    have countMass : (∑ v, (occurrences (fun i => (rows i).toFinset) v).card) = mass := by
      simpa only [mass,List.toFinset_card_of_nodup (rowSimple _)] using
        sum_occurrences (fun i => (rows i).toFinset)
    rw [← countMass]
    simp_rw [rankSupport,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter]
  have retained : M ≤ (2*b-1)*mass := by simpa only [total,massEq] using share
  exact ⟨kept,count,sublist,rowSimple,retained,sum_le_sum fun i _ => (sublist i).length_le⟩

/-- Under the per-label rank interval test, one can retain a vertex
slice carrying its sparse support weight share and split
it inside the original vertex budget at a sufficiently wide degree cap. -/
theorem exists_bounded_aligned_half_six_vertex_slice_at_width_with_fraction {n r D b : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (fraction : 3 ≤ b) (nLarge : b ≤ n) (widthPos : 0 < D) (widths : 3*(∑ i, (paths i).length) ≤ n*D)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      D) :
    let M := ∑ i, (paths i).length
    ∃ kept : Finset (Fin n), ∃ shift : Fin n → Fin D,
      let copies := shiftedListVertexPaths (keepVertexSetInRows paths kept) D (fun v => (shift v).val)
      (univ.biUnion fun i => (copies i).toFinset).card ≤ n ∧
      D*(univ.biUnion fun i => (copies i).toFinset).card ≤ D*(n/b)+2*(∑ i, (copies i).length) ∧
      M ≤ (2*b-1)*(∑ i, (copies i).length) ∧ (∑ i, (copies i).length) ≤ M ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) 6 ∧
      ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ D := by
  let M := ∑ i, (paths i).length
  obtain ⟨kept,count,sublist,rowSimple,retained,within⟩ :=
    exists_half_six_sparse_weighted_vertex_support paths simple (by omega : 0 < b) nLarge
  let rows := keepVertexSetInRows paths kept
  let mass := ∑ i, (rows i).length
  let beforeRows := Before rows
  have safeRows : HalfBridgeFree beforeRows 6 := by
    intro k fits bridge earlier
    exact half fits (bridge.mapPaths id Function.injective_id fun i _ _ step =>
      listBefore_of_sublist (simple i) (sublist i) step) earlier
  have chargeRows : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals rows v, (ranks.2-ranks.1)) < D :=
    fun v => (halfSixAlignmentTerminalRankCharge_keep_le paths simple kept v).trans_lt (charge v)
  obtain ⟨shift,low,_,safe⟩ :=
    exists_shiftedListVertexPaths_halfFree_six_of_alignment_terminal_charge_with_low_degree_zero rowSimple safeRows chargeRows
  let copy := shiftedListVertexPaths rows D (fun v => (shift v).val)
  have sourceCount : (univ.biUnion fun i => (rows i).toFinset).card ≤ kept.card := by
    apply card_le_card
    intro v hit
    obtain ⟨i,_,on⟩ := mem_biUnion.mp hit
    exact (mem_keepVertexSetInRows_iff.mp (List.mem_toFinset.mp on)).2
  have vertexDebit : D*(univ.biUnion fun i => (rows i).toFinset).card+2*mass ≤ D*n := by
    have vertexPart : D*(3*(univ.biUnion fun i => (rows i).toFinset).card) ≤ D*n := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ b*(n/b) := Nat.mul_le_mul fraction (count ▸ sourceCount)
        _ ≤ n := Nat.mul_div_le n b
    have massPart : 3*mass ≤ n*D := (Nat.mul_le_mul_left 3 within).trans widths
    nlinarith only [vertexPart,massPart]
  have fit : (univ.biUnion fun i => (copy i).toFinset).card ≤ n :=
    Nat.le_of_mul_le_mul_left ((shiftedListVertexPaths_support_charge rows rowSimple widthPos
      (fun v => (shift v).val) (fun v => (shift v).isLt) low).trans vertexDebit) widthPos
  have copiedMass : (∑ i, (copy i).length) = mass := by simp [copy,shiftedListVertexPaths,mass]
  refine ⟨kept,shift,fit,?_,?_,?_,?_,safe,shiftedListVertexPaths_degree_le rows D (fun v => (shift v).val) widthPos⟩
  · rw [copiedMass]
    exact (shiftedListVertexPaths_support_charge rows rowSimple widthPos
      (fun v => (shift v).val) (fun v => (shift v).isLt) low).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left D (count ▸ sourceCount)) _)
  · exact copiedMass.symm ▸ retained
  · exact copiedMass.symm ▸ within
  · intro i
    exact (rowSimple i).map (fun _ _ eq => congrArg Prod.fst eq)

/-- Under the per-label rank interval test, one can retain a vertex
slice carrying at least a fifth of the original incidences and split
it inside the original vertex budget at a sufficiently wide degree cap. -/
theorem exists_bounded_aligned_half_six_vertex_slice_at_width {n r D : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (nLarge : 3 ≤ n) (widthPos : 0 < D) (widths : 3*(∑ i, (paths i).length) ≤ n*D)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      D) :
    let M := ∑ i, (paths i).length
    ∃ kept : Finset (Fin n), ∃ shift : Fin n → Fin D,
      let copies := shiftedListVertexPaths (keepVertexSetInRows paths kept) D (fun v => (shift v).val)
      (univ.biUnion fun i => (copies i).toFinset).card ≤ n ∧
      M ≤ 5*(∑ i, (copies i).length) ∧ (∑ i, (copies i).length) ≤ M ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) 6 ∧
      ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ D := by
  obtain ⟨kept,shift,fit,_,retains,within,valid,safe,degrees⟩ :=
    exists_bounded_aligned_half_six_vertex_slice_at_width_with_fraction (b := 3)
      paths simple half le_rfl nLarge widthPos widths charge
  exact ⟨kept,shift,fit,retains,within,valid,safe,degrees⟩

/-- Under the per-label rank interval test, one can retain a vertex
slice carrying at least a fifth of the original incidences and split
it inside the original vertex budget at the original degree width. -/
theorem exists_bounded_aligned_half_six_vertex_slice {n r : ℕ} (paths : Fin r → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (nLarge : 3 ≤ n) (dense : n ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*(∑ i, (paths i).length)/n) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    ∃ kept : Finset (Fin n), ∃ shift : Fin n → Fin D,
      let copies := shiftedListVertexPaths (keepVertexSetInRows paths kept) D (fun v => (shift v).val)
      (univ.biUnion fun i => (copies i).toFinset).card ≤ n ∧
      M ≤ 5*(∑ i, (copies i).length) ∧ (∑ i, (copies i).length) ≤ M ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) 6 ∧
      ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ D := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  have nPos : 0 < n := by omega
  have widthPos : 0 < D := Nat.div_pos (by dsimp [M] at *; omega) nPos
  have widths : 3*M ≤ n*D := by
    have h := Nat.mod_add_div (4*M) n
    have rem := Nat.mod_lt (4*M) nPos
    change n ≤ M at dense
    change 3*M ≤ n*(4*M/n)
    omega
  exact exists_bounded_aligned_half_six_vertex_slice_at_width paths simple half nLarge widthPos widths charge

end OnlineReachabilityPreservers
