import OnlineReachabilityPreservers.HalfFiveLocalPartnerCleaning

/-! Remove branching cells from the opposite relation in arrival order.
At each vertex, the remaining relation is an increasing forest. Keeping
two thirds of that forest leaves only pairs and isolated rows. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A subset in which every vertex has at most one neighbor. -/
def HasAtMostOneNeighbor {I : Type*} (edge : I → I → Prop) (s : Finset I) : Prop :=
  ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s →
    (edge i j ∨ edge j i) → (edge i k ∨ edge k i) → j = k

private theorem HasAtMostOneNeighbor.union {I : Type*} [DecidableEq I]
    {edge : I → I → Prop} {a b : Finset I}
    (ha : HasAtMostOneNeighbor edge a) (hb : HasAtMostOneNeighbor edge b)
    (separate : ∀ ⦃i j⦄, i ∈ a → j ∈ b → ¬ (edge i j ∨ edge j i)) :
    HasAtMostOneNeighbor edge (a ∪ b) := by
  intro i j k hi hj hk ij ik
  rcases mem_union.mp hi with ia | ib
  · have ja := (mem_union.mp hj).resolve_right (fun jb => separate ia jb ij)
    have ka := (mem_union.mp hk).resolve_right (fun kb => separate ia kb ik)
    exact ha ia ja ka ij ik
  · have jb := (mem_union.mp hj).resolve_left (fun ja => separate ja ib ij.symm)
    have kb := (mem_union.mp hk).resolve_left (fun ka => separate ka ib ik.symm)
    exact hb ib jb kb ij ik

/-- An increasing relation with at most one successor has an induced
subgraph of maximum degree one on at least two thirds of every finite set. -/
theorem exists_large_set_at_most_one_neighbor_of_unique_successor {I : Type*} [LinearOrder I]
    (edge : I → I → Prop) (increases : ∀ ⦃i j⦄, edge i j → i < j)
    (unique : ∀ ⦃i j k⦄, edge i j → edge i k → j = k) (s : Finset I) :
    ∃ kept ⊆ s, HasAtMostOneNeighbor edge kept ∧ 2 * s.card ≤ 3 * kept.card := by
  classical
  refine s.strongInductionOn ?_
  intro s ih
  have extend (added removed : Finset I) (within : added ⊆ removed) (removeInside : removed ⊆ s)
      (removeSome : removed.Nonempty) (safe : HasAtMostOneNeighbor edge added)
      (worth : 2 * removed.card ≤ 3 * added.card)
      (separate : ∀ ⦃i j⦄, i ∈ added → j ∈ s \ removed → ¬ (edge i j ∨ edge j i)) :
      ∃ kept ⊆ s, HasAtMostOneNeighbor edge kept ∧ 2 * s.card ≤ 3 * kept.card := by
    have smaller : s \ removed ⊂ s := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨sdiff_subset, ?_⟩
      intro same
      obtain ⟨i, on⟩ := removeSome
      have rest : i ∈ s \ removed := same.symm ▸ removeInside on
      exact (mem_sdiff.mp rest).2 on
    obtain ⟨rest, restInside, restSafe, restWorth⟩ := ih _ smaller
    have disjoint : Disjoint added rest := disjoint_left.mpr fun i ai ri =>
      (mem_sdiff.mp (restInside ri)).2 (within ai)
    refine ⟨added ∪ rest, union_subset (within.trans removeInside) (restInside.trans sdiff_subset),
      safe.union restSafe (fun {_ _} i j => separate i (restInside j)), ?_⟩
    rw [card_union_of_disjoint disjoint]
    have used := card_sdiff_add_card_eq_card removeInside
    omega
  let parents := s.filter (fun v => ∃ u ∈ s, edge u v)
  by_cases some : parents.Nonempty
  · let v := parents.min' some
    have vParent : v ∈ parents := min'_mem _ _
    have vOn : v ∈ s := (mem_filter.mp vParent).1
    let children := s.filter (fun u => edge u v)
    have childrenNonempty : children.Nonempty := by
      obtain ⟨u, us, uv⟩ := (mem_filter.mp vParent).2
      exact ⟨u, mem_filter.mpr ⟨us, uv⟩⟩
    have vNotChild : v ∉ children := fun on =>
      (increases (mem_filter.mp on).2).false
    have childIsLeaf {u w} (uc : u ∈ children) (ws : w ∈ s) (wu : edge w u) : False := by
      have uParent : u ∈ parents := mem_filter.mpr ⟨(mem_filter.mp uc).1, w, ws, wu⟩
      exact ((min'_le _ _ uParent).not_gt) (increases (mem_filter.mp uc).2)
    have childNeighbor {u w} (uc : u ∈ children) (ws : w ∈ s)
        (adj : edge u w ∨ edge w u) : w = v := by
      rcases adj with uw | wu
      · exact unique uw (mem_filter.mp uc).2
      · exact (childIsLeaf uc ws wu).elim
    by_cases many : 2 ≤ children.card
    · let removed := insert v children
      have inside : removed ⊆ s := insert_subset vOn (filter_subset _ _)
      have vRemoved : v ∈ removed := mem_insert_self _ _
      refine extend children removed (subset_insert _ _) inside ⟨v, vRemoved⟩
        (fun {_ _ _} uc wc _ adj _ => ?_) ?_ ?_
      · exact (vNotChild (childNeighbor uc (mem_filter.mp wc).1 adj ▸ wc)).elim
      · rw [card_insert_of_notMem vNotChild]
        omega
      · intro u w uc outside adj
        have wEq := childNeighbor uc (mem_sdiff.mp outside).1 adj
        exact (mem_sdiff.mp outside).2 (wEq.symm ▸ vRemoved)
    · have single : children.card = 1 := by
        have positive := card_pos.mpr childrenNonempty
        omega
      obtain ⟨u, one⟩ := card_eq_one.mp single
      have uChild : u ∈ children := one.symm ▸ mem_singleton_self u
      have uOn : u ∈ s := (mem_filter.mp uChild).1
      have uv : u ≠ v := (increases (mem_filter.mp uChild).2).ne
      let added : Finset I := {u, v}
      let next := s.filter (fun w => edge v w)
      let removed := added ∪ next
      have addedInside : added ⊆ s := insert_subset uOn (singleton_subset_iff.mpr vOn)
      have inside : removed ⊆ s := union_subset addedInside (filter_subset _ _)
      have addCard : added.card = 2 := by
        change ({u, v} : Finset I).card = 2
        rw [card_insert_of_notMem (by simpa only [mem_singleton] using uv), card_singleton]
      have nextCard : next.card ≤ 1 := by
        apply card_le_one_iff.mpr
        intro a b aOn bOn
        exact unique (mem_filter.mp aOn).2 (mem_filter.mp bOn).2
      have removeCard : removed.card ≤ 3 := by
        change (added ∪ next).card ≤ 3
        exact (card_union_le _ _).trans (by omega)
      have addSafe : HasAtMostOneNeighbor edge added := by
        intro i j k hi hj hk ij ik
        have ijNe : i ≠ j := by
          rintro rfl
          exact ij.elim (fun h => (increases h).false) (fun h => (increases h).false)
        have ikNe : i ≠ k := by
          rintro rfl
          exact ik.elim (fun h => (increases h).false) (fun h => (increases h).false)
        simp only [added, mem_insert, mem_singleton] at hi hj hk
        rcases hi with rfl | rfl
        · exact (hj.resolve_left (Ne.symm ijNe)).trans (hk.resolve_left (Ne.symm ikNe)).symm
        · exact (hj.resolve_right (Ne.symm ijNe)).trans (hk.resolve_right (Ne.symm ikNe)).symm
      refine extend added removed subset_union_left inside ⟨v, mem_union_left _ (by simp [added])⟩
        addSafe (by omega) ?_
      intro i w iOn outside adj
      obtain ⟨wOn, wOff⟩ := mem_sdiff.mp outside
      simp only [added, mem_insert, mem_singleton] at iOn
      rcases iOn with rfl | rfl
      · have wEq := childNeighbor uChild wOn adj
        exact wOff (mem_union_left _ (by simp [added, wEq]))
      · rcases adj with vw | wv
        · exact wOff (mem_union_right _ (mem_filter.mpr ⟨wOn, vw⟩))
        · have wChild : w ∈ children := mem_filter.mpr ⟨wOn, wv⟩
          have wEq := mem_singleton.mp (one ▸ wChild)
          exact wOff (mem_union_left _ (by simp [added, wEq]))
  · refine ⟨s, Subset.refl _, ?_, by omega⟩
    intro i j k hi hj _ edgeIJ _
    exfalso
    rcases edgeIJ with ij | ji
    · exact some ⟨j, mem_filter.mpr ⟨hj, i, hi, ij⟩⟩
    · exact some ⟨i, mem_filter.mpr ⟨hi, j, hj, ji⟩⟩


local notation "Before" => SourceAudit.BeforeIn

/-- The earlier row of an opposite pair is directed to the later row
at each vertex of its common support. -/
def LaterOppositeAtVertex {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (x : V) (i j : Fin p) : Prop :=
  i < j ∧ OppositeAtVertex rows x i j

/-- An occurrence with multiple later partners is where the local
opposite graph can violate the unique-successor condition. -/
def MultipleLaterOppositePartners {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (i : Fin p) (x : V) : Prop :=
  ∃ j k, j ≠ k ∧ LaterOppositeAtVertex rows x i j ∧ LaterOppositeAtVertex rows x i k
/-- Remove each incidence with more than one later opposite partner. -/
noncomputable def discardMultipleLaterPartners {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (i : Fin p) : List V := by
  classical
  exact (rows i).filter fun x => decide (¬ MultipleLaterOppositePartners rows i x)

/-- The branching cells counted before any deletion. -/
noncomputable def multipleLaterPartnerCount {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) : ℕ := by
  classical
  exact ∑ i, ((rows i).toFinset.filter (fun x => MultipleLaterOppositePartners rows i x)).card

/-- If two later partners meet an occurrence in a half-three-free input,
at least one reverses a comparison from that occurrence to a later vertex,
and has no reverse comparison from an earlier vertex into the occurrence. -/
theorem multipleLaterOppositePartners_has_first_common {V : Type*} [DecidableEq V] {p k : ℕ}
    {rows : Fin p → List V} (free : HalfBridgeFree (Before rows) k) (three : 3 ≤ k)
    {i : Fin p} {x : V} (branch : MultipleLaterOppositePartners rows i x) :
    ∃ j, LaterOppositeAtVertex rows x i j ∧ ¬ LaterReversePartner rows x i j := by
  classical
  obtain ⟨j,k,different, first, second⟩ := branch
  by_cases left : LaterReversePartner rows x i j
  · exact ⟨k, second, fun right => different (laterReversePartner_unique free three left right)⟩
  · exact ⟨j, first, left⟩

/-- After erasing branching cells, each local opposite graph has
a unique successor in the arrival order. Keeping two thirds of each
such forest gives local partner uniqueness. -/
theorem exists_local_opposite_partner_sublists_of_branching_count {V : Type*}
    [Fintype V] [DecidableEq V] {p : ℕ} (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      2 * (∑ i, (rows i).length) ≤
        3 * (∑ i, (kept i).length) + 2 * multipleLaterPartnerCount rows := by
  classical
  let pruned := discardMultipleLaterPartners rows
  let marks (i : Fin p) := (pruned i).toFinset
  have prunedSub (i : Fin p) : (pruned i).Sublist (rows i) := List.filter_sublist
  have prunedSimple (i : Fin p) : (pruned i).Nodup := (prunedSub i).nodup (simple i)
  have pruneSpec {i x} : x ∈ pruned i ↔ x ∈ rows i ∧ ¬ MultipleLaterOppositePartners rows i x := by
    simp [pruned, discardMultipleLaterPartners]
  have branchCharge : (∑ i, (pruned i).length) + multipleLaterPartnerCount rows =
      ∑ i, (rows i).length := by
    rw [multipleLaterPartnerCount, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have eq : (pruned i).toFinset =
        (rows i).toFinset.filter (fun x => ¬ MultipleLaterOppositePartners rows i x) := by
      ext x
      simp only [List.mem_toFinset, mem_filter, pruneSpec]
    rw [← List.toFinset_card_of_nodup (prunedSimple i), eq,
      ← List.toFinset_card_of_nodup (simple i), add_comm]
    exact card_filter_add_card_filter_not (fun x => MultipleLaterOppositePartners rows i x)
  let relation (x : V) := LaterOppositeAtVertex rows x
  let edge (x : V) (i j : Fin p) := i ∈ occurrences marks x ∧ relation x i j
  have oneSuccessor (x : V) {i j k : Fin p} (ij : edge x i j) (ik : edge x i k) : j = k := by
    by_contra different
    have present : x ∈ pruned i := List.mem_toFinset.mp ((mem_occurrences (marks := marks)).mp ij.1)
    exact (pruneSpec.mp present).2 ⟨j,k,different,ij.2,ik.2⟩
  have setExists (x : V) :=
    exists_large_set_at_most_one_neighbor_of_unique_successor (edge x)
      (fun {_ _} e => e.2.1) (fun {_ _ _} a b => oneSuccessor x a b) (occurrences marks x)
  choose retained contained safe retainedCount using setExists
  let kept (i : Fin p) := (pruned i).filter fun x => decide (i ∈ retained x)
  have keptSub (i : Fin p) : (kept i).Sublist (rows i) :=
    List.filter_sublist.trans (prunedSub i)
  have keptSimple (i : Fin p) : (kept i).Nodup := (keptSub i).nodup (simple i)
  have member {i x} : x ∈ kept i ↔ i ∈ retained x := by
    simp only [kept, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun on => ⟨List.mem_toFinset.mp ((mem_occurrences (marks := marks)).mp (contained x on)), on⟩⟩
  have subSpec {i x y} (h : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (keptSub i) h
  have lift {i j x} (compare : OppositeAtVertex kept x i j) : OppositeAtVertex rows x i j := by
    obtain ⟨y, h | h⟩ := compare
    · exact ⟨y, Or.inl ⟨subSpec h.1, subSpec h.2⟩⟩
    · exact ⟨y, Or.inr ⟨subSpec h.1, subSpec h.2⟩⟩
  have linked {i j x} (compare : OppositeAtVertex kept x i j) (ii : i ∈ retained x)
      (jj : j ∈ retained x) : edge x i j ∨ edge x j i := by
    rcases lt_or_gt_of_ne compare.ne_rows with before | after
    · exact Or.inl ⟨contained x ii, before, lift compare⟩
    · exact Or.inr ⟨contained x jj, after, (lift compare).symm⟩
  have finalUnique : UniqueOppositePartnersAtVertices kept := by
    intro x i j k left right
    obtain ⟨onI, onJ⟩ := left.mem_both
    have ii := member.mp onI
    have jj := member.mp onJ
    have kk := member.mp right.mem_both.2
    exact safe x ii jj kk (linked left ii jj) (linked right ii kk)
  have exactOcc (x : V) : occurrences (fun i => (kept i).toFinset) x = retained x := by
    ext i
    simp only [mem_occurrences, List.mem_toFinset, member]
  have mass : 2 * (∑ i, (pruned i).length) ≤ 3 * (∑ i, (kept i).length) := by
    have sumBound := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => retainedCount x)
    rw [← mul_sum, ← mul_sum, sum_occurrences marks] at sumBound
    simp only [← exactOcc] at sumBound
    rw [sum_occurrences] at sumBound
    simpa only [marks, List.toFinset_card_of_nodup (prunedSimple _),
      List.toFinset_card_of_nodup (keptSimple _)] using sumBound
  exact ⟨kept, keptSub, finalUnique, by omega⟩


/-- The opposite row pairs, counted once in arrival order. -/
noncomputable def orderedOppositePairs {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) : Finset (Fin p × Fin p) := by
  classical
  exact univ.filter fun q => ∃ x, LaterOppositeAtVertex rows x q.1 q.2

theorem mem_orderedOppositePairs {V : Type*} [DecidableEq V] {p : ℕ}
    {rows : Fin p → List V} {q : Fin p × Fin p} :
    q ∈ orderedOppositePairs rows ↔ ∃ x, LaterOppositeAtVertex rows x q.1 q.2 := by
  classical
  simp [orderedOppositePairs]

private theorem distinct_common_vertices_force_laterReversePartner {V : Type*} [DecidableEq V]
    {p k : ℕ} {rows : Fin p → List V} (free : HalfBridgeFree (Before rows) k) (two : 2 ≤ k)
    {i j : Fin p} (earlier : i < j) {x y : V} (different : x ≠ y)
    (xi : x ∈ rows i) (xj : x ∈ rows j) (yi : y ∈ rows i) (yj : y ∈ rows j) :
    LaterReversePartner rows x i j ∨ LaterReversePartner rows y i j := by
  rcases listBefore_total xi yi different with xy | yx <;>
    rcases listBefore_total xj yj different with p | q
  · exact (no_parallel_list_steps free two earlier.ne xy p).elim
  · exact Or.inr ⟨earlier, x, xy, q⟩
  · exact Or.inl ⟨earlier, y, yx, p⟩
  · exact (no_parallel_list_steps free two earlier.ne yx q).elim

/-- Branching cells charge distinct opposite pairs. The cell is
the first common vertex of the earlier row of its charged pair. -/
theorem multipleLaterPartnerCount_le_pairs {V : Type*} [Fintype V] [DecidableEq V]
    {p k : ℕ} (rows : Fin p → List V) (free : HalfBridgeFree (Before rows) k) (three : 3 ≤ k) :
    multipleLaterPartnerCount rows ≤ (orderedOppositePairs rows).card := by
  classical
  let bad (i : Fin p) := (rows i).toFinset.filter (fun x => MultipleLaterOppositePartners rows i x)
  let cells := (univ : Finset (Fin p)).sigma bad
  have first {z : Fin p × V} (h : MultipleLaterOppositePartners rows z.1 z.2) :
      ∃ j, LaterOppositeAtVertex rows z.2 z.1 j ∧ ¬ LaterReversePartner rows z.2 z.1 j :=
    multipleLaterOppositePartners_has_first_common free three h
  let choosePair (z : cells) : Fin p :=
    (first (z := (z.val.1, z.val.2)) (mem_filter.mp (mem_sigma.mp z.property).2).2).choose
  have chosen (z : cells) :
      LaterOppositeAtVertex rows z.val.2 z.val.1 (choosePair z) ∧
        ¬ LaterReversePartner rows z.val.2 z.val.1 (choosePair z) :=
    Classical.choose_spec (first (z := (z.val.1, z.val.2))
      (mem_filter.mp (mem_sigma.mp z.property).2).2)
  let charge (z : cells) : (orderedOppositePairs rows) :=
    ⟨(z.val.1, choosePair z), mem_orderedOppositePairs.mpr ⟨z.val.2, (chosen z).1⟩⟩
  have injective : Function.Injective charge := by
    intro za zb same
    have samePair : (za.val.1, choosePair za) = (zb.val.1, choosePair zb) := congrArg Subtype.val same
    have sameRow : za.val.1 = zb.val.1 := congrArg Prod.fst samePair
    have sameMate : choosePair za = choosePair zb := congrArg Prod.snd samePair
    have firstA := chosen za
    have firstB := chosen zb
    rw [← sameRow, ← sameMate] at firstB
    have equal : za.val.2 = zb.val.2 := by
      by_contra different
      rcases distinct_common_vertices_force_laterReversePartner free (by omega) firstA.1.1 different
        firstA.1.2.mem_both.1 firstA.1.2.mem_both.2 firstB.1.2.mem_both.1 firstB.1.2.mem_both.2 with a | b
      · exact firstA.2 a
      · exact firstB.2 b
    exact Subtype.ext (Sigma.ext sameRow (heq_of_eq equal))
  have count := Fintype.card_le_of_injective charge injective
  rwa [Fintype.card_coe, Fintype.card_coe, card_sigma] at count

/-- Every common vertex except the first in the earlier row charges
a distinct input incidence other than the first cell of its row. -/
theorem orderedOppositePairs_sum_common_sub_one_le_tail_mass {V : Type*} [Fintype V] [DecidableEq V]
    {p k : ℕ} (rows : Fin p → List V) (free : HalfBridgeFree (Before rows) k) (three : 3 ≤ k) :
    (∑ a ∈ orderedOppositePairs rows, (((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 1)) ≤
      ∑ i, ((rows i).drop 1).length := by
  classical
  let pairs := orderedOppositePairs rows
  let charges (a : Fin p × Fin p) := (univ : Finset V).filter (fun x => LaterReversePartner rows x a.1 a.2)
  let triples := pairs.sigma charges
  let original := (univ : Finset (Fin p)).sigma (fun i => ((rows i).drop 1).toFinset)
  have bound : triples.card ≤ original.card := by
    apply card_le_card_of_injOn (fun z : Σ _ : Fin p × Fin p, V => (⟨z.1.1, z.2⟩ : Σ _ : Fin p, V))
    · intro z on
      have admitted := (mem_filter.mp (mem_sigma.mp on).2).2
      obtain ⟨_, _, before, _⟩ := admitted
      refine mem_sigma.mpr ⟨mem_univ _, List.mem_toFinset.mpr ?_⟩
      cases hrow : rows z.1.1 with
      | nil => exact (by simpa [hrow] using before.2.1 : False).elim
      | cons head tail =>
        have tailMem : z.2 ∈ head :: tail := by simpa only [hrow] using before.2.1
        rcases List.mem_cons.mp tailMem with isHead | onTail
        · have order := before.2.2
          rw [hrow, isHead, List.idxOf_cons_self] at order
          omega
        · simpa only [hrow, List.drop_succ_cons, List.drop_zero] using onTail
    · rintro ⟨⟨i,j⟩,v⟩ first ⟨⟨i',j'⟩,v'⟩ second equal
      have parent : i = i' := congrArg Sigma.fst equal
      have vertex : v = v' := congrArg (fun z : Σ _ : Fin p, V => z.2) equal
      subst i'
      subst v'
      have mate : j = j' := laterReversePartner_unique free three
        (mem_filter.mp (mem_sigma.mp first).2).2 (mem_filter.mp (mem_sigma.mp second).2).2
      subst j'
      rfl
  have perPair (a : Fin p × Fin p) (on : a ∈ pairs) :
      ((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 1 ≤ (charges a).card := by
    let common := (rows a.1).toFinset ∩ (rows a.2).toFinset
    let other := common.filter fun x => ¬ LaterReversePartner rows x a.1 a.2
    obtain ⟨_, earlier, _⟩ := mem_orderedOppositePairs.mp on
    have small : other.card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro v w hv hw
      by_contra different
      obtain ⟨vCommon, notV⟩ := mem_filter.mp hv
      obtain ⟨wCommon, notW⟩ := mem_filter.mp hw
      obtain ⟨vi,vj⟩ := mem_inter.mp vCommon
      obtain ⟨wi,wj⟩ := mem_inter.mp wCommon
      exact (distinct_common_vertices_force_laterReversePartner free (by omega) earlier different
        (List.mem_toFinset.mp vi) (List.mem_toFinset.mp vj)
        (List.mem_toFinset.mp wi) (List.mem_toFinset.mp wj)).elim notV notW
    have split : (common.filter (fun x => LaterReversePartner rows x a.1 a.2)).card +
        other.card = common.card := card_filter_add_card_filter_not _
    have inside : (common.filter (fun x => LaterReversePartner rows x a.1 a.2)) ⊆ charges a := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    have cap := card_le_card inside
    change common.card - 1 ≤ (charges a).card
    omega
  calc
    _ ≤ ∑ a ∈ pairs, (charges a).card := sum_le_sum perPair
    _ = triples.card := (card_sigma _ _).symm
    _ ≤ original.card := bound
    _ ≤ _ := by
      rw [card_sigma]
      exact sum_le_sum (fun i _ => List.toFinset_card_le _)


/-- Every common vertex except the first in the earlier row charges
a distinct input incidence, even across all opposite pairs. -/
theorem orderedOppositePairs_sum_common_sub_one_le_mass {V : Type*} [Fintype V] [DecidableEq V]
    {p k : ℕ} (rows : Fin p → List V) (free : HalfBridgeFree (Before rows) k) (three : 3 ≤ k) :
    (∑ a ∈ orderedOppositePairs rows, (((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 1)) ≤
      ∑ i, (rows i).length := by
  exact (orderedOppositePairs_sum_common_sub_one_le_tail_mass rows free three).trans
    (Finset.sum_le_sum fun i _ => (List.drop_sublist _ _).length_le)


/-- If every opposite pair has at least t+1 common vertices,
the branching incidences have total mass at most M/t. -/
theorem multipleLaterPartnerCount_mul_le_mass_of_long_common {V : Type*} [Fintype V]
    [DecidableEq V] {p k t : ℕ} (rows : Fin p → List V)
    (free : HalfBridgeFree (Before rows) k) (three : 3 ≤ k)
    (large : ∀ a ∈ orderedOppositePairs rows,
      t + 1 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card) :
    t * multipleLaterPartnerCount rows ≤ ∑ i, (rows i).length := by
  classical
  calc
    _ ≤ t * (orderedOppositePairs rows).card :=
      Nat.mul_le_mul_left _ (multipleLaterPartnerCount_le_pairs rows free three)
    _ = ∑ _ ∈ orderedOppositePairs rows, t := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ orderedOppositePairs rows, (((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 1) :=
      sum_le_sum fun a on => by have bound := large a on; omega
    _ ≤ _ := orderedOppositePairs_sum_common_sub_one_le_mass rows free three

/-- Erasing branching incidences and fitting each local forest into
pairs and singletons preserves at least three fifths of the mass if
the initial branching incidences carry at most one tenth. -/
theorem exists_local_opposite_partner_sublists_of_small_branching {V : Type*}
    [Fintype V] [DecidableEq V] {p : ℕ} (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (small : 10 * multipleLaterPartnerCount rows ≤ ∑ i, (rows i).length) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 3 * (∑ i, (rows i).length) ≤ 5 * (∑ i, (kept i).length) := by
  obtain ⟨kept, sublist, unique, retained⟩ :=
    exists_local_opposite_partner_sublists_of_branching_count rows simple
  exact ⟨kept, sublist, unique, by omega⟩

/-- Branching in an ordered row restriction also occurs in the original rows. -/
theorem MultipleLaterOppositePartners.of_sublists {V : Type*} [DecidableEq V] {p : ℕ}
    {rows kept : Fin p → List V} (simple : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) {i : Fin p} {v : V}
    (branch : MultipleLaterOppositePartners kept i v) : MultipleLaterOppositePartners rows i v := by
  have step {i x y} (h : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (sub i) h
  have lift {x i j} (h : LaterOppositeAtVertex kept x i j) : LaterOppositeAtVertex rows x i j := by
    obtain ⟨lt,y,ij | ji⟩ := h
    · exact ⟨lt,y,Or.inl ⟨step ij.1,step ij.2⟩⟩
    · exact ⟨lt,y,Or.inr ⟨step ji.1,step ji.2⟩⟩
  obtain ⟨j,k,apart,left,right⟩ := branch
  exact ⟨j,k,apart,lift left,lift right⟩

end OnlineReachabilityPreservers
