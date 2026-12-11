import OnlineReachabilityPreservers.CommonPartitionCleaning
import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.LiteralFullBridgeBudget

/-! Count only the occupied copies and pieces in the original-width
split before fitting the starting-average caps. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

section Counts

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

private def usedBlockCount (size width : ℕ) : ℕ :=
  (size+width-1)/width

private theorem blockSlot_lt_usedBlockCount {size width slot : ℕ} (positive : 0 < width)
    (inside : slot*width < size) : slot < usedBlockCount size width := by
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Nat.succ_mul]
  omega

omit [LinearOrder I] in
private theorem usedBlockCount_average_width (size : I → ℕ) {M : ℕ}
    (positive : 0 < Fintype.card I) (dense : Fintype.card I ≤ M) (mass : ∑ i, size i ≤ M) :
    4*(∑ i, usedBlockCount (size i) (4*M/Fintype.card I)) ≤ 5*Fintype.card I := by
  let q := Fintype.card I
  let width := 4*M/q
  obtain ⟨widthPos,_,_⟩ := four_average_width positive dense
  change 0 < width at widthPos
  have localBound (i : I) : width * usedBlockCount (size i) width ≤ size i + (width-1) := by
    rw [usedBlockCount, show size i + width - 1 = size i + (width-1) by omega, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have total : width * (∑ i, usedBlockCount (size i) width) ≤ M+q*(width-1) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i, (size i + (width-1)) := sum_le_sum (fun i _ => localBound i)
      _ = (∑ i, size i)+q*(width-1) := by simp [sum_add_distrib,q]
      _ ≤ M+q*(width-1) := Nat.add_le_add_right mass _
  have fit := Nat.lt_mul_div_succ (4*M) positive
  change 4*M < q*(width+1) at fit
  rw [Nat.mul_add,Nat.mul_one] at fit
  have split : q*width = q*(width-1)+q := by
    calc
      _ = q*((width-1)+1) := congrArg (q*·) (by omega)
      _ = _ := by ring
  apply (Nat.mul_le_mul_right_iff widthPos).mp
  change (4*(∑ i, usedBlockCount (size i) width))*width ≤ (5*q)*width
  calc
    _ = 4*(width * (∑ i, usedBlockCount (size i) width)) := by ring
    _ ≤ 4*(M+q*(width-1)) := Nat.mul_le_mul_left _ total
    _ ≤ (5*q)*width := by rw [mul_assoc,split]; rw [split] at fit; omega

omit [LinearOrder I] [LinearOrder V] [Fintype V] in
private theorem card_block_slots_le_usedBlockCount {sets : I → Finset V} {width : ℕ}
    (positive : 0 < width) (support : Finset (BlockIndex sets width))
    (occupied : ∀ b ∈ support, b.snd.val*width < (sets b.fst).card) :
    support.card ≤ ∑ i, usedBlockCount (sets i).card width := by
  let pack (b : support) : Σ i : I, Fin (usedBlockCount (sets i).card width) :=
    ⟨b.val.fst,⟨b.val.snd.val,blockSlot_lt_usedBlockCount positive (occupied _ b.property)⟩⟩
  have lift : Function.Injective pack := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ eq
    have parent : i = j := congrArg Sigma.fst eq
    subst j
    apply Subtype.ext
    have slot : x.val = y.val := congrArg (fun u : Σ i : I, Fin (usedBlockCount (sets i).card width) =>
      u.snd.val) eq
    exact congrArg (Sigma.mk i) (Fin.ext slot)
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_injective pack lift

private theorem predecessor_count_lt_of_mem {J : Type*} [LinearOrder J] {s : Finset J}
    {x : J} (present : x ∈ s) : (predecessors s x).card < s.card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
  intro same
  have hit : x ∈ predecessors s x := same.symm ▸ present
  exact (lt_irrefl x) (mem_filter.mp hit).2

/-- Occupied vertex copies and row pieces use at most five quarters of
their respective original budgets at the starting-average widths. -/
theorem occupied_list_regularization_counts
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) {n p M : ℕ}
    (vertices : Fintype.card V = n) (rows : Fintype.card I = p)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M) :
    let pieces := listRegularizedPaths paths (4*M/n) (4*M/p)
    4*(activeListVertices pieces).card ≤ 5*n ∧ 4*(activeListIndices pieces).card ≤ 5*p := by
  subst n
  subst p
  let D := 4*M/Fintype.card V
  let L := 4*M/Fintype.card I
  let copies := splitListVertices paths D
  let pieces := listRegularizedPaths paths D L
  let vertexSets := occurrences (fun i => (paths i).toFinset)
  let rowSets := fun i => (copies i).toFinset
  obtain ⟨dPos,_,_⟩ := four_average_width hn dense
  obtain ⟨lPos,_,_⟩ := four_average_width hp long
  have originalMass : (∑ i, (paths i).toFinset.card) = ∑ i, (paths i).length :=
    sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (simple i))
  have vertexMass : (∑ v, (vertexSets v).card) ≤ M := by
    change (∑ v, (occurrences (fun i => (paths i).toFinset) v).card) ≤ M
    rw [sum_occurrences, originalMass]
    exact upper
  have rowMass : (∑ i, (rowSets i).card) ≤ M := by
    refine (sum_congr rfl (fun i _ => ?_)).le.trans upper
    change (copies i).toFinset.card = (paths i).length
    rw [List.toFinset_card_of_nodup (splitListVertices_simple paths D i (simple i)), splitListVertices_length]
  have goodVertex (v : ListVertexBlockIndex paths D) (on : v ∈ activeListVertices pieces) :
      v.snd.val*D < (vertexSets v.fst).card := by
    obtain ⟨piece,_,hit⟩ := mem_biUnion.mp on
    have oldHit : v ∈ copies piece.fst :=
      (mem_localPathBlock.mp (List.mem_toFinset.mp hit)).1
    obtain ⟨label,_,rfl⟩ := List.mem_map.mp oldHit
    have present : piece.fst ∈ vertexSets label.val := mem_occurrences.mpr (List.mem_toFinset.mpr label.property)
    change ((predecessors (vertexSets label.val) piece.fst).card / D)*D < _
    exact (Nat.div_mul_le_self _ _).trans_lt (predecessor_count_lt_of_mem present)
  have goodRow (i : ListBlockIndex copies L) (on : i ∈ activeListIndices pieces) :
      i.snd.val*L < (rowSets i.fst).card := by
    obtain ⟨v,hit⟩ := List.exists_mem_of_ne_nil (pieces i) (mem_filter.mp on).2
    obtain ⟨present,rank⟩ := mem_localPathBlock.mp hit
    have before := List.idxOf_lt_length_of_mem present
    rw [← rank]
    apply (Nat.div_mul_le_self _ _).trans_lt
    change (copies i.fst).idxOf v < (copies i.fst).toFinset.card
    rwa [List.toFinset_card_of_nodup (splitListVertices_simple paths D i.fst (simple i.fst))]
  exact ⟨(Nat.mul_le_mul_left 4 (card_block_slots_le_usedBlockCount dPos _ goodVertex)).trans
      (usedBlockCount_average_width (fun v => (vertexSets v).card) hn dense vertexMass),
    (Nat.mul_le_mul_left 4 (card_block_slots_le_usedBlockCount lPos _ goodRow)).trans
      (usedBlockCount_average_width (fun i => (rowSets i).card) hp long rowMass)⟩

end Counts


/-- Count only the occupied supports after width splitting and deletion.
This permits the stronger trimming ratio 4/5 on each support. -/
theorem regularization_list_frozen_after_occupied_width_sublists
    {half : Bool} {k n p M retention : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    {kept : ListBlockIndex (splitListVertices rows (4*M/n)) (4*M/p) →
      List (ListVertexBlockIndex rows (4*M/n))}
    (sub : ∀ i, (kept i).Sublist (listRegularizedPaths rows (4*M/n) (4*M/p) i))
    (allowed : localOrderAdmissible half k kept)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (lower : 25*(retention+2)*M ≤ 32*retention*(∑ i, (kept i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let raw := listRegularizedPaths rows D L
  obtain ⟨dPos,_,_⟩ := four_average_width hn dense
  obtain ⟨lPos,_,_⟩ := four_average_width hp long
  obtain ⟨total,len,deg⟩ := regularization_list_mass_caps rows simple D L dPos lPos
  have keepSimple (i : _) : (kept i).Nodup :=
    (sub i).nodup (listRegularizedPaths_simple rows simple D L i)
  have keepLen (i : _) : (kept i).length ≤ (raw i).length := (sub i).length_le
  have vertices : activeListVertices kept ⊆ activeListVertices raw := by
    intro v on
    obtain ⟨i,_,atRow⟩ := mem_biUnion.mp on
    exact mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp atRow))⟩
  have indices : activeListIndices kept ⊆ activeListIndices raw := by
    intro i on
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro empty
    exact (mem_filter.mp on).2 (List.sublist_nil.mp (empty ▸ sub i))
  have originalCounts : 4*(activeListVertices raw).card ≤ 5*n ∧ 4*(activeListIndices raw).card ≤ 5*p := by
    exact occupied_list_regularization_counts rows simple (Fintype.card_fin n) (Fintype.card_fin p)
      hn hp dense long upper
  have vFit : 4*Fintype.card (activeListVertices kept) ≤ 5*n := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left 4 (card_le_card vertices)).trans originalCounts.1
  have pFit : 4*Fintype.card (activeListIndices kept) ≤ 5*p := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left 4 (card_le_card indices)).trans originalCounts.2
  have capD (v : activeListVertices kept) :
      (occurrences (fun i => (activeListPaths kept i).toFinset) v).card ≤ D := by
    apply (activeListPaths_degree_le kept v).trans
    apply le_trans _ (deg v.val)
    apply card_le_card
    intro i hi
    have present := (mem_occurrences (marks := fun j => (kept j).toFinset)).mp hi
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp present)))
  have capL (i : activeListIndices kept) : (activeListPaths kept i).length ≤ L := by
    rw [activeListPaths_length kept keepSimple i]
    exact (keepLen i.val).trans (len i.val)
  exact regularization_list_frozen_after_caps_with_ratios_of_mass
    (retention := retention) (vNum := 4) (vDen := 5) (pNum := 4) (pDen := 5)
    (activeListPaths kept) (activeListPaths_simple kept keepSimple)
    (activeListPaths_admissible kept keepSimple allowed)
    hn hp dense long (by decide) (by decide) (by decide) (by decide) vFit pFit capL capD
    (by rw [activeListPaths_mass kept keepSimple]; exact ((sum_le_sum fun i _ => keepLen i).trans_eq total).trans upper)
    (by rw [activeListPaths_mass kept keepSimple]; exact lower)

/-- Through cutoff three, both original budgets and all four
starting-average caps hold with at least one eighth of the input mass. -/
theorem regularization_list_frozen_occupied_short {half : Bool} {k n p : ℕ} (short : k ≤ 3)
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (allowed : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4*M/n
  let L := 4*M/p
  let raw := listRegularizedPaths rows D L
  obtain ⟨dPos,_,_⟩ := four_average_width hn dense
  obtain ⟨lPos,_,_⟩ := four_average_width hp long
  have total := (regularization_list_mass_caps rows simple D L dPos lPos).1
  have legal : localOrderAdmissible half k raw := by
    cases half
    · exact listRegularizedPaths_fullFree_short simple allowed short D L
    · exact listRegularizedPaths_halfFree_short simple allowed short D L
  apply regularization_list_frozen_after_occupied_width_sublists rows simple
    (fun _ => List.Sublist.refl _) legal hn hp dense long le_rfl
  change 25*(8+2)*M ≤ 32*8*(∑ i, (raw i).length)
  rw [total]
  omega

/-- A literal family through cutoff three keeps the same retention and
all four caps after enforcing distinct nonempty output paths. -/
theorem regularization_literal_frozen_occupied_short {half : Bool} {k n p : ℕ}
    (two : 2 ≤ k) (short : k ≤ 3)
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (allowed : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vCap,q,qCap,clean,inj,nonempty,simple,legal,retains,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 8)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense (by decide)
      (fun long => regularization_list_frozen_occupied_short short rows (fun i => (valid i).2)
        allowed hn hp dense long)
  exact ⟨v,vCap,q,qCap,clean,inj,(fun i => ⟨nonempty i,simple i⟩),legal,retains,upper,caps⟩

/-- The literal half benchmark at cutoff two has a full-bridge-free
cleaning with both original budgets and all four starting-average caps. -/
theorem localOrderDistinctExtremal_frozen_full_two_from_half {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 2) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 2 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 2 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        BridgeFree (Before clean) 2 ∧ M ≤ 8*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨paths,distinct,valid,halfFree,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 2) true hp feasible
  have free := (halfBridgeFree_iff_full_of_le_two paths (by decide : 2 ≤ 2)).mp halfFree
  exact ⟨paths,distinct,valid,halfFree,maximal,
    regularization_literal_frozen_occupied_short (half := false) (by decide) (by decide)
      paths distinct valid free hn hp dense⟩

end OnlineReachabilityPreservers
