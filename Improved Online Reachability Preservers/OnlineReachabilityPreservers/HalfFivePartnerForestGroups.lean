import OnlineReachabilityPreservers.HalfFiveBoundedLocalPartners
import OnlineReachabilityPreservers.HalfFivePartnerForestRepair
import OnlineReachabilityPreservers.ShortReturnVertexPacking

/-! Keep bounded groups in the incidence forests after erasing branching occurrences. -/

namespace OnlineReachabilityPreservers

open Finset Relation

local notation "Before" => SourceAudit.BeforeIn

private theorem reflTransGen_le_of_increasing {I : Type*} [LinearOrder I] {edge : I → I → Prop}
    (increases : ∀ ⦃i j⦄, edge i j → i < j) {i j : I}
    (path : ReflTransGen edge i j) : i ≤ j := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact ih.trans (increases step).le

/-- A finite ordered forest can be cut into blocks of size at most `B` by
deleting at most one vertex for every `B+1` original vertices. Every
surviving edge stays in one block. -/
theorem exists_small_blocks_of_unique_successor {I : Type*} [LinearOrder I]
    (edge : I → I → Prop) (increases : ∀ ⦃i j⦄, edge i j → i < j)
    (unique : ∀ ⦃i j k⦄, edge i j → edge i k → j = k)
    (s : Finset I) (B : ℕ) :
    ∃ kept ⊆ s, ∃ group : I → I,
      (∀ i ∈ kept, group i ∈ kept) ∧
      (∀ a, (kept.filter (fun i => group i = a)).card ≤ B) ∧
      (∀ ⦃i j⦄, i ∈ kept → j ∈ kept → edge i j → group i = group j) ∧
      B*s.card ≤ (B+1)*kept.card := by
  classical
  refine s.strongInductionOn ?_
  intro s ih
  let within (i j : I) := i ∈ s ∧ j ∈ s ∧ edge i j
  let ancestors (v : I) := s.filter fun u => ReflTransGen within u v
  have withinLe {i j} (p : ReflTransGen within i j) : i ≤ j :=
    reflTransGen_le_of_increasing (fun {_ _} h => increases h.2.2) p
  have addBlock (removed added : Finset I) (group : I → I)
      (removedSub : removed ⊆ s) (addedSub : added ⊆ removed) (nonempty : removed.Nonempty)
      (gMem : ∀ i ∈ added, group i ∈ added)
      (gSmall : ∀ a, (added.filter (fun i => group i = a)).card ≤ B)
      (gEdge : ∀ ⦃i j⦄, i ∈ added → j ∈ added → edge i j → group i = group j)
      (separate : ∀ ⦃i j⦄, i ∈ added → j ∈ s \ removed → ¬(edge i j ∨ edge j i))
      (paid : B*removed.card ≤ (B+1)*added.card) :
      ∃ kept ⊆ s, ∃ block : I → I,
        (∀ i ∈ kept, block i ∈ kept) ∧
        (∀ a, (kept.filter (fun i => block i = a)).card ≤ B) ∧
        (∀ ⦃i j⦄, i ∈ kept → j ∈ kept → edge i j → block i = block j) ∧
        B*s.card ≤ (B+1)*kept.card := by
    have smaller : s \ removed ⊂ s := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨sdiff_subset, ?_⟩
      obtain ⟨i,on⟩ := nonempty
      intro same
      exact (mem_sdiff.mp (same.symm ▸ removedSub on)).2 on
    obtain ⟨rest,restSub,old,oldMem,oldSmall,oldEdge,oldPaid⟩ := ih _ smaller
    have disjoint : Disjoint added rest :=
      disjoint_left.mpr fun i on other => (mem_sdiff.mp (restSub other)).2 (addedSub on)
    let block (i : I) := if i ∈ added then group i else old i
    have sameNew {i} (on : i ∈ added) : block i = group i := ite_eq_left on
    have sameOld {i} (on : i ∈ rest) : block i = old i :=
      ite_eq_right fun other => disjoint_left.mp disjoint other on
    refine ⟨added ∪ rest, union_subset (addedSub.trans removedSub) (restSub.trans sdiff_subset),
      block, ?_, ?_, ?_, ?_⟩
    · intro i on
      rcases mem_union.mp on with new | old
      · rw [sameNew new]
        exact mem_union_left _ (gMem i new)
      · rw [sameOld old]
        exact mem_union_right _ (oldMem i old)
    · intro a
      by_cases aNew : a ∈ added
      · refine (card_le_card (fun i h => ?_)).trans (gSmall a)
        obtain ⟨on,eq⟩ := mem_filter.mp h
        rcases mem_union.mp on with new | old
        · exact mem_filter.mpr ⟨new,(sameNew new).symm.trans eq⟩
        · exact (disjoint_left.mp disjoint aNew ((sameOld old).symm.trans eq ▸ oldMem i old)).elim
      · refine (card_le_card (fun i h => ?_)).trans (oldSmall a)
        obtain ⟨on,eq⟩ := mem_filter.mp h
        rcases mem_union.mp on with new | old
        · exact (aNew ((sameNew new).symm.trans eq ▸ gMem i new)).elim
        · exact mem_filter.mpr ⟨old,(sameOld old).symm.trans eq⟩
    · intro i j onI onJ h
      rcases mem_union.mp onI with newI | oldI <;> rcases mem_union.mp onJ with newJ | oldJ
      · rw [sameNew newI,sameNew newJ]
        exact gEdge newI newJ h
      · exact (separate newI (restSub oldJ) (Or.inl h)).elim
      · exact (separate newJ (restSub oldI) (Or.inr h)).elim
      · rw [sameOld oldI,sameOld oldJ]
        exact oldEdge oldI oldJ h
    · rw [card_union_of_disjoint disjoint, Nat.mul_add]
      calc
        _ = B*(s \ removed).card + B*removed.card := by
          rw [← Nat.mul_add, card_sdiff_add_card_eq_card removedSub]
        _ ≤ (B+1)*rest.card + (B+1)*added.card := Nat.add_le_add oldPaid paid
        _ = _ := Nat.add_comm _ _
  have noCross {v x y} (on : x ∈ ancestors v) (notRoot : x ≠ v)
      (outside : y ∈ s \ ancestors v) : ¬(edge x y ∨ edge y x) := by
    have xOn := (mem_filter.mp on).1
    have xPath := (mem_filter.mp on).2
    obtain ⟨yOn,yOut⟩ := mem_sdiff.mp outside
    intro adj
    apply yOut
    refine mem_filter.mpr ⟨yOn,?_⟩
    rcases adj with out | inward
    · obtain same | ⟨c,step,rest⟩ := xPath.cases_head
      · exact (notRoot same).elim
      · exact (unique out step.2.2).symm ▸ rest
    · exact xPath.head ⟨yOn,xOn,inward⟩
  let large := s.filter fun v => B < (ancestors v).card
  by_cases hasLarge : large.Nonempty
  · let root := large.min' hasLarge
    have rootLarge : root ∈ large := min'_mem _ _
    have rootOn := (mem_filter.mp rootLarge).1
    have big := (mem_filter.mp rootLarge).2
    let added := (ancestors root).erase root
    have rootAncestor : root ∈ ancestors root := mem_filter.mpr ⟨rootOn,.refl⟩
    have child {i} (on : i ∈ added) :
        ∃ c, ReflTransGen within i c ∧ within c root := by
      obtain eq | ⟨c,walk,step⟩ := ((mem_filter.mp (mem_of_mem_erase on)).2).cases_tail
      · exact ((ne_of_mem_erase on) eq.symm).elim
      · exact ⟨c,walk,step⟩
    let group (i : I) := if h : i ∈ added then Classical.choose (child h) else i
    have stepToRoot {i} (on : i ∈ added) : within (group i) root := by
      simpa only [group,dite_eq_left on] using (Classical.choose_spec (child on)).2
    have toGroup {i} (on : i ∈ added) : ReflTransGen within i (group i) := by
      simpa only [group,dite_eq_left on] using (Classical.choose_spec (child on)).1
    have groupOf {i c} (on : i ∈ added)
        (path : ReflTransGen within i c) (step : within c root) : group i = c := by
      have rightUnique : Relator.RightUnique within := fun {_ _ _} a b => unique a.2.2 b.2.2
      rcases ReflTransGen.total_of_right_unique rightUnique (toGroup on) path with p | p
      · obtain eq | ⟨next,e,rest⟩ := p.cases_head
        · exact eq
        · have nextRoot := unique e.2.2 (stepToRoot on).2.2
          exact ((increases step.2.2).not_ge (withinLe (nextRoot ▸ rest))).elim
      · obtain eq | ⟨next,e,rest⟩ := p.cases_head
        · exact eq.symm
        · have nextRoot := unique e.2.2 step.2.2
          exact ((increases (stepToRoot on).2.2).not_ge (withinLe (nextRoot ▸ rest))).elim
    apply addBlock (ancestors root) added group (filter_subset _ _) (erase_subset _ _)
      ⟨root,rootAncestor⟩
    · intro i on
      have step := stepToRoot on
      exact mem_erase.mpr ⟨(increases step.2.2).ne,mem_filter.mpr ⟨step.1,.single step⟩⟩
    · intro a
      by_cases hit : (added.filter fun i => group i = a).Nonempty
      · obtain ⟨i,on⟩ := hit
        have ar : within a root := (mem_filter.mp on).2 ▸ stepToRoot (mem_filter.mp on).1
        have small : (ancestors a).card ≤ B := by
          by_contra! big
          have member : a ∈ large := mem_filter.mpr ⟨ar.1,big⟩
          exact ((min'_le _ _ member).not_gt) (increases ar.2.2)
        apply (card_le_card (fun j present => ?_)).trans small
        obtain ⟨jOn,eq⟩ := mem_filter.mp present
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase jOn)).1,eq ▸ toGroup jOn⟩
      · rw [not_nonempty_iff_eq_empty.mp hit,card_empty]
        exact Nat.zero_le _
    · intro i j onI onJ h
      have next : within i j :=
        ⟨(mem_filter.mp (mem_of_mem_erase onI)).1,(mem_filter.mp (mem_of_mem_erase onJ)).1,h⟩
      exact groupOf onI ((toGroup onJ).head next) (stepToRoot onJ)
    · exact fun {_ _} on outside => noCross (mem_of_mem_erase on) (ne_of_mem_erase on) outside
    · have count : added.card+1 = (ancestors root).card := card_erase_add_one rootAncestor
      rw [← count,Nat.mul_add,Nat.add_mul]
      simp only [Nat.mul_one,one_mul]
      omega
  · by_cases some : s.Nonempty
    · let root := s.max' some
      have rootOn : root ∈ s := max'_mem _ _
      have rootAncestor : root ∈ ancestors root := mem_filter.mpr ⟨rootOn,.refl⟩
      refine addBlock (ancestors root) (ancestors root) (fun _ => root) (filter_subset _ _)
        Subset.rfl ⟨root,rootAncestor⟩ (fun _ _ => rootAncestor) ?_ (fun {_ _} _ _ _ => rfl) ?_ ?_
      · have small : (ancestors root).card ≤ B := by
          by_contra! big
          exact hasLarge ⟨root,mem_filter.mpr ⟨rootOn,big⟩⟩
        exact fun a => (card_filter_le _ _).trans small
      · intro i j on outside edge
        by_cases eq : i = root
        · subst i
          have jOn := (mem_sdiff.mp outside).1
          rcases edge with out | inward
          · exact ((le_max' _ _ jOn).not_gt) (increases out)
          · exact (mem_sdiff.mp outside).2 (mem_filter.mpr ⟨jOn,.single ⟨jOn,rootOn,inward⟩⟩)
        · exact noCross on eq outside edge
      · exact Nat.mul_le_mul_right _ (by omega)
    · have empty := not_nonempty_iff_eq_empty.mp some
      subst s
      exact ⟨∅,Subset.rfl,id,by simp,by simp,by simp,by simp⟩

/-- Keep original incidence groups when the degree fits; otherwise
cut the ordered forest of later opposite partners into groups. -/
theorem exists_capped_opposite_sublists_of_unique_later_at_high_degree {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (B : ℕ)
    (noBranch : ∀ ⦃i x⦄, B < (occurrences (fun j => (rows j).toFinset) x).card →
      x ∈ rows i → ¬ MultipleLaterOppositePartners rows i x) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ v, ∃ groups, CappedPathPartition (occurrences (fun i => (kept i).toFinset) v)
        (OppositeAtVertex kept v) B groups) ∧
      B * (∑ i, (rows i).length) ≤ (B+1) * (∑ i, (kept i).length) := by
  classical
  let marks (i : Fin p) := (rows i).toFinset
  let edge (x : V) (i j : Fin p) := i ∈ occurrences marks x ∧ LaterOppositeAtVertex rows x i j
  have oneSuccessor (x : V) (high : B < (occurrences marks x).card) {i j k : Fin p} (ij : edge x i j) (ik : edge x i k) : j = k := by
    by_contra different
    have present : x ∈ rows i := List.mem_toFinset.mp ((mem_occurrences (marks := marks)).mp ij.1)
    exact noBranch high present ⟨j,k,different,ij.2,ik.2⟩
  have setExists (x : V) : ∃ s ⊆ occurrences marks x, ∃ group : Fin p → Fin p,
      (∀ a, (s.filter (fun i => group i = a)).card ≤ B) ∧
      (∀ ⦃i j⦄, i ∈ s → j ∈ s → edge x i j → group i = group j) ∧
      B*(occurrences marks x).card ≤ (B+1)*s.card := by
    by_cases high : B < (occurrences marks x).card
    · obtain ⟨s,sub,group,_,cap,consistent,count⟩ :=
        exists_small_blocks_of_unique_successor (edge x) (fun {_ _} e => e.2.1)
          (fun {_ _ _} a b => oneSuccessor x high a b) (occurrences marks x) B
      exact ⟨s,sub,group,cap,consistent,count⟩
    · by_cases occupied : (occurrences marks x).Nonempty
      · exact ⟨occurrences marks x,Subset.rfl,fun _ => (occurrences marks x).min' occupied,
          fun _ => (card_filter_le _ _).trans (Nat.le_of_not_gt high),
          fun {_ _} _ _ _ => rfl,Nat.mul_le_mul_right _ (Nat.le_succ B)⟩
      · have empty : occurrences marks x = ∅ := not_nonempty_iff_eq_empty.mp occupied
        rw [empty]
        exact ⟨∅,Subset.rfl,id,by simp,by simp,by simp⟩
  choose retained contained group groupCap groupSafe retainedCount using setExists
  let kept (i : Fin p) := (rows i).filter fun x => decide (i ∈ retained x)
  have keptSub (i : Fin p) : (kept i).Sublist (rows i) := List.filter_sublist
  have keptSimple (i : Fin p) : (kept i).Nodup := (keptSub i).nodup (simple i)
  have member {i x} : x ∈ kept i ↔ i ∈ retained x := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun on => ⟨List.mem_toFinset.mp ((mem_occurrences (marks := marks)).mp
      (contained x on)),on⟩⟩
  have subSpec {i x y} (h : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (keptSub i) h
  have lift {i j x} (compare : OppositeAtVertex kept x i j) : OppositeAtVertex rows x i j := by
    obtain ⟨y,h | h⟩ := compare
    · exact ⟨y,Or.inl ⟨subSpec h.1,subSpec h.2⟩⟩
    · exact ⟨y,Or.inr ⟨subSpec h.1,subSpec h.2⟩⟩
  have exactOcc (x : V) : occurrences (fun i => (kept i).toFinset) x = retained x := by
    ext i
    simp only [mem_occurrences,List.mem_toFinset,member]
  refine ⟨kept,keptSub,?_,?_⟩
  · intro x
    rw [exactOcc]
    apply CappedPathPartition.of_labels (label := group x) _ _ _ (groupCap x)
    intro i j compare
    have ii := member.mp compare.mem_both.1
    have jj := member.mp compare.mem_both.2
    refine ⟨ii,jj,?_⟩
    rcases lt_or_gt_of_ne compare.ne_rows with before | after
    · exact groupSafe x ii jj ⟨contained x ii,before,lift compare⟩
    · exact (groupSafe x jj ii ⟨contained x jj,after,(lift compare).symm⟩).symm
  · have sumBound := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => retainedCount x)
    rw [← mul_sum,← mul_sum,sum_occurrences marks] at sumBound
    simp only [← exactOcc] at sumBound
    rw [sum_occurrences] at sumBound
    simpa only [marks,List.toFinset_card_of_nodup (simple _),
      List.toFinset_card_of_nodup (keptSimple _)] using sumBound

/-- Keep opposite comparisons within bounded incidence groups, at a cost
of one occurrence per oversized-component charge. -/
theorem exists_capped_opposite_sublists_of_unique_later {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (B : ℕ)
    (noBranch : ∀ ⦃i x⦄, x ∈ rows i → ¬ MultipleLaterOppositePartners rows i x) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ v, ∃ groups, CappedPathPartition (occurrences (fun i => (kept i).toFinset) v)
        (OppositeAtVertex kept v) B groups) ∧
      B * (∑ i, (rows i).length) ≤ (B+1) * (∑ i, (kept i).length) :=
  exists_capped_opposite_sublists_of_unique_later_at_high_degree rows simple B
    (fun {_ _} _ on => noBranch on)

/-- Discard the branching occurrences, then cut the remaining ordered
opposite forests into groups at the given size. -/
theorem exists_capped_opposite_sublists_of_branching_count {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (B : ℕ) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ v, ∃ groups, CappedPathPartition (occurrences (fun i => (kept i).toFinset) v)
        (OppositeAtVertex kept v) B groups) ∧
      B * (∑ i, (rows i).length) ≤ (B+1) * (∑ i, (kept i).length) + B * multipleLaterPartnerCount rows := by
  classical
  let pruned := discardMultipleLaterPartners rows
  have prunedSub (i : Fin p) : (pruned i).Sublist (rows i) := List.filter_sublist
  have prunedSimple (i : Fin p) : (pruned i).Nodup := (prunedSub i).nodup (simple i)
  have pruneSpec {i x} : x ∈ pruned i ↔ x ∈ rows i ∧ ¬ MultipleLaterOppositePartners rows i x := by
    simp [pruned,discardMultipleLaterPartners]
  have noBranch {i x} (on : x ∈ pruned i) : ¬ MultipleLaterOppositePartners pruned i x := by
    have step {i x y} (h : Before pruned i x y) : Before rows i x y :=
      listBefore_of_sublist (simple i) (prunedSub i) h
    have lift {x i j} (h : LaterOppositeAtVertex pruned x i j) : LaterOppositeAtVertex rows x i j := by
      obtain ⟨lt,y,ij | ji⟩ := h
      · exact ⟨lt,y,Or.inl ⟨step ij.1,step ij.2⟩⟩
      · exact ⟨lt,y,Or.inr ⟨step ji.1,step ji.2⟩⟩
    rintro ⟨j,k,apart,left,right⟩
    exact (pruneSpec.mp on).2 ⟨j,k,apart,lift left,lift right⟩
  have branchCharge : (∑ i, (pruned i).length) + multipleLaterPartnerCount rows =
      ∑ i, (rows i).length := by
    rw [multipleLaterPartnerCount,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have eq : (pruned i).toFinset =
        (rows i).toFinset.filter (fun x => ¬ MultipleLaterOppositePartners rows i x) := by
      ext x
      simp only [List.mem_toFinset,mem_filter,pruneSpec]
    rw [← List.toFinset_card_of_nodup (prunedSimple i),eq,
      ← List.toFinset_card_of_nodup (simple i),add_comm]
    exact card_filter_add_card_filter_not (fun x => MultipleLaterOppositePartners rows i x)
  obtain ⟨kept,sub,groups,paid⟩ := exists_capped_opposite_sublists_of_unique_later pruned prunedSimple B
    (fun {_ _} on => noBranch on)
  refine ⟨kept,fun i => (sub i).trans (prunedSub i),groups,?_⟩
  rw [← branchCharge,Nat.mul_add]
  exact Nat.add_le_add_right paid _


/-- Count branching cells only at vertices whose degree exceeds the
width. A vertex already within the width needs no split. -/
noncomputable def highDegreeBranchingCount {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (B : ℕ) : ℕ := by
  classical
  exact ∑ i, ((rows i).toFinset.filter (fun x =>
    B < (occurrences (fun j => (rows j).toFinset) x).card ∧
      MultipleLaterOppositePartners rows i x)).card

theorem highDegreeBranchingCount_le {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (B : ℕ) :
    highDegreeBranchingCount rows B ≤ multipleLaterPartnerCount rows := by
  classical
  apply sum_le_sum
  intro i _
  exact card_le_card (fun x on => mem_filter.mpr ⟨(mem_filter.mp on).1,(mem_filter.mp on).2.2⟩)

/-- Delete a branching incidence only if its vertex still needs copying
at the chosen degree width. -/
noncomputable def discardHighDegreeBranching {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (B : ℕ) (i : Fin p) : List V := by
  classical
  exact (rows i).filter fun x => decide (¬
    (B < (occurrences (fun j => (rows j).toFinset) x).card ∧ MultipleLaterOppositePartners rows i x))

theorem discardHighDegreeBranching_sublist {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (B : ℕ) (i : Fin p) :
    (discardHighDegreeBranching rows B i).Sublist (rows i) := List.filter_sublist

theorem discardHighDegreeBranching_mass {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (B : ℕ) :
    (∑ i, (discardHighDegreeBranching rows B i).length) + highDegreeBranchingCount rows B =
      ∑ i, (rows i).length := by
  classical
  rw [highDegreeBranchingCount,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let bad (x : V) :=
    B < (occurrences (fun j => (rows j).toFinset) x).card ∧ MultipleLaterOppositePartners rows i x
  have keptSimple := (discardHighDegreeBranching_sublist rows B i).nodup (simple i)
  have eq : (discardHighDegreeBranching rows B i).toFinset =
      (rows i).toFinset.filter (fun x => ¬ bad x) := by
    ext x
    simp only [discardHighDegreeBranching,bad,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter]
  rw [← List.toFinset_card_of_nodup keptSimple,eq,
    ← List.toFinset_card_of_nodup (simple i),add_comm]
  exact card_filter_add_card_filter_not bad

theorem not_high_degree_branching_after_pruning {V : Type*} [DecidableEq V] {p : ℕ}
    {rows kept : Fin p → List V} {B : ℕ} (simple : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (discardHighDegreeBranching rows B i))
    {i : Fin p} {x : V} (on : x ∈ kept i)
    (high : B < (occurrences (fun j => (kept j).toFinset) x).card) :
    ¬ MultipleLaterOppositePartners kept i x := by
  intro branch
  have original (j : Fin p) : (kept j).Sublist (rows j) :=
    (sub j).trans (discardHighDegreeBranching_sublist rows B j)
  have deg : (occurrences (fun j => (kept j).toFinset) x).card ≤
      (occurrences (fun j => (rows j).toFinset) x).card := by
    apply card_le_card
    intro j seen
    have old := (original j).subset (List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp seen))
    exact mem_occurrences.mpr (List.mem_toFinset.mpr old)
  have keptPruned := (sub i).subset on
  have notBad : ¬ (B < (occurrences (fun j => (rows j).toFinset) x).card ∧
      MultipleLaterOppositePartners rows i x) := by
    simpa only [discardHighDegreeBranching,List.mem_filter,decide_eq_true_eq] using
      (List.mem_filter.mp keptPruned).2
  exact notBad ⟨high.trans_le deg,branch.of_sublists simple original⟩

theorem highDegreeBranchingCount_eq_zero_after_pruning {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} {rows kept : Fin p → List V} {B : ℕ} (simple : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (discardHighDegreeBranching rows B i)) :
    highDegreeBranchingCount kept B = 0 := by
  classical
  unfold highDegreeBranchingCount
  apply sum_eq_zero
  intro i _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v on
  obtain ⟨present,high,branch⟩ := mem_filter.mp on
  exact not_high_degree_branching_after_pruning simple sub (List.mem_toFinset.mp present) high branch

/-- Delete branching incidences only at overfull vertices. At every
other vertex keep the complete incidence group unchanged. -/
theorem exists_capped_opposite_sublists_of_high_degree_branching_count
    {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (B : ℕ) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ v, ∃ groups, CappedPathPartition (occurrences (fun i => (kept i).toFinset) v)
        (OppositeAtVertex kept v) B groups) ∧
      B*(∑ i, (rows i).length) ≤ (B+1)*(∑ i, (kept i).length) + B*highDegreeBranchingCount rows B := by
  let pruned := discardHighDegreeBranching rows B
  have prunedSub (i : Fin p) : (pruned i).Sublist (rows i) :=
    discardHighDegreeBranching_sublist rows B i
  have prunedSimple (i : Fin p) : (pruned i).Nodup := (prunedSub i).nodup (simple i)
  obtain ⟨kept,sub,groups,paid⟩ := exists_capped_opposite_sublists_of_unique_later_at_high_degree
    pruned prunedSimple B (fun {_ _} high on =>
      not_high_degree_branching_after_pruning simple (fun i => List.Sublist.refl _) on high)
  refine ⟨kept,fun i => (sub i).trans (prunedSub i),groups,?_⟩
  rw [← discardHighDegreeBranching_mass rows simple B,Nat.mul_add]
  exact Nat.add_le_add_right paid _

/-- Repair capped vertex groups, then apply a row packing that preserves
the cutoff, width, mass, degrees, and light-piece count. -/
theorem regularization_list_frozen_half_five_of_high_degree_branching_using
    {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M)
    (room : 3*M + 4*highDegreeBranchingCount rows (4*M/n) ≤ 4*(∑ i, (rows i).length))
    (pack : ∀ (sizes : Fin n → ℕ) (copies : Fin p → List (Σₗ v : Fin n, Fin (sizes v))),
      (∀ i, (copies i).Nodup) → HalfBridgeFree (Before copies) 5 →
      (∀ i, ((copies i).map Sigma.fst).Sublist (rows i)) →
      ∃ (counts : Fin p → ℕ)
        (pieces : (Σₗ i : Fin p, Fin (counts i)) → List (Σₗ v : Fin n, Fin (sizes v))),
        (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
        (∀ i, (pieces i).length ≤ 4*M/p) ∧
        (∑ i, (pieces i).length) = ∑ i, (copies i).length ∧
        (∀ x, (occurrences (fun i => (pieces i).toFinset) x).card =
          (occurrences (fun i => (copies i).toFinset) x).card) ∧
        ({i ∈ univ | (pieces i).length ≤ (4*M/p)/2} :
          Finset (Σₗ i : Fin p, Fin (counts i))).card ≤ p) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let S := ∑ i, (rows i).length
  let D := 4*M/n
  let debt := highDegreeBranchingCount rows D
  have dLarge : 4 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (Nat.mul_le_mul_left _ dense)
  obtain ⟨kept,sub,groups,paid⟩ := exists_capped_opposite_sublists_of_high_degree_branching_count rows simple D
  let K := ∑ i, (kept i).length
  have capped : K ≤ M := (sum_le_sum (fun i _ => (sub i).length_le)).trans upper
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree : HalfBridgeFree (Before kept) 5 :=
    localOrderAdmissible_of_sublist (half := true) (k := 5) simple sub free
  change D*S ≤ (D+1)*K + D*debt at paid
  have enoughK : 3*M ≤ 5*K := by
    have charged : D*(3*M) + 4*D*debt ≤ 4*((D+1)*K) + 4*D*debt := calc
      _ = D*(3*M+4*debt) := by ring
      _ ≤ D*(4*S) := Nat.mul_le_mul_left _ room
      _ = 4*(D*S) := by ring
      _ ≤ 4*((D+1)*K + D*debt) := Nat.mul_le_mul_left _ paid
      _ = _ := by ring
    have bound : D*(3*M) ≤ D*(5*K) := calc
      _ ≤ 4*((D+1)*K) := Nat.le_of_add_le_add_right charged
      _ = (4*(D+1))*K := by ring
      _ ≤ (5*D)*K := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left bound (by omega)
  obtain ⟨sizes,copies,copySimple,copyFree,projection,degree,light⟩ :=
    copies_of_capped_vertex_partitions (half := true) (cutoff := 5)
      keptSimple (OppositeAtVertex kept) groups (by
        intro sizes copies _ step together
        refine keptFree.split_list_vertices_five_of_no_split_return Sigma.fst (fun {_ _ _} h => step h) ?_
        intro i j x y z first second eq
        have last : Before kept j y.fst x.fst := eq.symm ▸ step second
        exact together eq first.1 second.2.1 ⟨y.fst,Or.inl ⟨step first,last⟩⟩)
  have lengthEq (i : Fin p) : (copies i).length = (kept i).length := by
    exact (List.length_map Sigma.fst).symm.trans (congrArg List.length (projection i))
  have massEq : (∑ i, (copies i).length) = K := sum_congr rfl (fun i _ => lengthEq i)
  have projectSub (i : Fin p) : ((copies i).map Sigma.fst).Sublist (rows i) :=
    (projection i).symm ▸ sub i
  apply regularization_list_frozen_after_grouped_width_splits_of_mass_using (half := true) (k := 5)
    copies hn hp dense long (massEq.trans_le capped) degree light
  · exact pack sizes copies copySimple copyFree projectSub
  · dsimp only
    rw [massEq]
    intro R lostV lostI sumPay vert row
    have positive : (0 : ℝ) < M := by exact_mod_cast hn.trans_le dense
    have low : 3*(M:ℝ) ≤ 5*(K:ℝ) := by exact_mod_cast enoughK
    have high : (K:ℝ) ≤ M := by exact_mod_cast capped
    have pay : (K:ℝ) ≤ R + (lostV+lostI : ℕ) := by exact_mod_cast sumPay
    have small {c loss : ℕ} (room : 2*M ≤ c) (charge : 4*c*loss ≤ K^2) :
        8*(M:ℝ)*loss ≤ (K:ℝ)^2 := by
      have scaled : 8*M*loss ≤ K^2 := calc
        _ = (4*(2*M))*loss := by ring
        _ ≤ 4*c*loss := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)
        _ ≤ K^2 := charge
      exact_mod_cast scaled
    have vCharge := small (half_average_width_capacity hn) vert
    have rCharge := small (half_average_width_capacity hp) row
    have curve := mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ 17*(M:ℝ)-5*(K:ℝ) by linarith)
    have balance : (M:ℝ)*(K-R-(lostV+lostI : ℕ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos positive.le (by linarith)
    have paidReal : (M:ℝ)*(102*M) ≤ (M:ℝ)*(200*R) := by
      push_cast at balance
      nlinarith only [curve,vCharge,rCharge,balance]
    exact_mod_cast (le_of_mul_le_mul_left paidReal positive)

/-- Pay for branching only where the original upper degree width
actually requires a split. -/
theorem regularization_list_frozen_half_five_of_component_room_and_high_degree_branching
    {n p M groupCutoff : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M)
    (groupRadius : groupCutoff = 4 ∨ groupCutoff = 5)
    (componentCap : ∀ i, ∀ x ∈ rows i,
      (shortReturnRowComponent rows groupCutoff i x).card ≤ 4*M/p)
    (room : 3*M + 4*highDegreeBranchingCount rows (4*M/n) ≤ 4*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_high_degree_branching_using rows simple free
    hn hp dense long upper room
  intro sizes copies copySimple copyFree projectSub
  have rowRoom : HasCappedShortReturnPartition copies (4*M/p) groupCutoff := by
    apply (hasCappedShortReturnPartition_iff_component_room _ _ _).mpr
    intro i x on
    have onRow := (projectSub i).subset (List.mem_map_of_mem (f := Sigma.fst) on)
    exact (shortReturnRowComponent_card_le_project_sublist
      (W := Σₗ v : Fin n, Fin (sizes v)) Sigma.fst simple projectSub groupCutoff i x).trans
      (componentCap i x.fst onRow)
  rcases groupRadius with rfl | rfl
  · exact split_of_cappedShortReturnPartition_half_five_of_radius_one copySimple copyFree rowRoom
  · exact split_of_cappedShortReturnPartition (half := true) (cutoff := 5) copySimple copyFree rowRoom

/-- The branching and retained-mass test needs only the direct opposite
row groups at cutoff five. -/
theorem regularization_list_frozen_half_five_of_component_room_and_repair_mass_with_path_cutoff
    {n p M groupCutoff : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M)
    (groupRadius : groupCutoff = 4 ∨ groupCutoff = 5)
    (componentCap : ∀ i, ∀ x ∈ rows i,
      (shortReturnRowComponent rows groupCutoff i x).card ≤ 4*M/p)
    (room : 3*M + 4*multipleLaterPartnerCount rows ≤ 4*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_component_room_and_high_degree_branching
    rows simple free hn hp dense long upper groupRadius componentCap
    ((Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (highDegreeBranchingCount_le rows (4*M/n))) _).trans room)

/-- Use the original benchmarks even when earlier deletions leave a smaller
input. If its incidence mass is `S` and its branching count is `T`,
the guard `3*M + 4*T ≤ 4*S` pays for forest repair and both trims. -/
theorem regularization_list_frozen_half_five_of_component_room_and_repair_mass {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M) (upper : (∑ i, (rows i).length) ≤ M)
    (componentCap : ∀ i, ∀ x ∈ rows i,
      (shortReturnRowComponent rows 5 i x).card ≤ 4*M/p)
    (room : 3*M + 4*multipleLaterPartnerCount rows ≤ 4*(∑ i, (rows i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_component_room_and_repair_mass_with_path_cutoff
    rows simple free hn hp dense long upper (Or.inr rfl) componentCap room

/-- Bounded short-return components can replace an upper length bound
on the whole original row. Group the repaired vertex incidences first,
then fit their projected short-return row groups at the original width. -/
theorem regularization_list_frozen_half_five_of_row_components_and_branching_count {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (componentCap : ∀ i, ∀ x ∈ rows i,
      (shortReturnRowComponent rows 5 i x).card ≤ 4*(∑ j, (rows j).length)/p)
    (branching : 4*multipleLaterPartnerCount rows ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_component_room_and_repair_mass
    rows simple free hn hp dense long le_rfl componentCap
  omega

/-- For length-capped half-five families, a small number of branching
incidences permits forest groups at the original degree width. -/
theorem regularization_list_frozen_half_five_of_capped_rows_and_branching_count {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (lengthCap : ∀ i, (rows i).length ≤ 4*(∑ j, (rows j).length)/p)
    (branching : 4*multipleLaterPartnerCount rows ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_row_components_and_branching_count
    rows simple free hn hp dense long _ branching
  intro i x _
  exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans (lengthCap i))

end OnlineReachabilityPreservers
