import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin
import OnlineReachabilityPreservers.HalfFiveDegreeCutCleaning

/-!
# Half-five degree cuts and row-pair thresholds

Every new half-five obstruction after a degree cut uses a shared
witness and two copies of one original vertex on a pair of rows. A
threshold in the earlier row prescribes which of its incidences to
remove. For each pair this realizes a minimum deletion among masks
confined to the earlier row. The union of pair masks can share an
incidence, and its actual cardinality determines the mass guarantee.
-/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {n p : ℕ}

/-- Earlier copied incidences whose original vertex has a different
copy in the later row. -/
def separatedDegreePairVertices (paths : Fin p → List (Fin n)) (D : ℕ) (a b : Fin p) :
    Finset (ListVertexBlockIndex paths D) :=
  (splitListVertices paths D a).toFinset.filter fun v =>
    ∃ w ∈ (splitListVertices paths D b).toFinset, w.fst = v.fst ∧ w ≠ v

/-- At a threshold on the earlier row, remove the earlier shared
witnesses and the later separated endpoints. -/
def degreePairThresholdVertices (paths : Fin p → List (Fin n)) (D : ℕ) (a b : Fin p)
    (threshold : ℕ) : Finset (ListVertexBlockIndex paths D) :=
  let first := splitListVertices paths D a
  let last := splitListVertices paths D b
  ((first.toFinset ∩ last.toFinset).filter fun x => first.idxOf x < threshold) ∪
    ((separatedDegreePairVertices paths D a b).filter fun v => threshold ≤ first.idxOf v)

private theorem degreePairThresholdVertices_subset (paths : Fin p → List (Fin n)) (D : ℕ)
    (a b : Fin p) (threshold : ℕ) :
    degreePairThresholdVertices paths D a b threshold ⊆ (splitListVertices paths D a).toFinset := by
  exact union_subset ((filter_subset _ _).trans inter_subset_left)
    ((filter_subset _ _).trans (filter_subset _ _))

/-- Union of the earlier-row deletions for all ordered pairs. -/
def degreePairThresholdDeletion (paths : Fin p → List (Fin n)) (D : ℕ)
    (threshold : Fin p → Fin p → ℕ) : Finset (Fin p × ListVertexBlockIndex paths D) :=
  ((univ : Finset (Fin p × Fin p)).filter fun i => i.1 < i.2).biUnion fun i =>
    (degreePairThresholdVertices paths D i.1 i.2 (threshold i.1 i.2)).image fun v => (i.1,v)

theorem degreePairThresholdDeletion_subset (paths : Fin p → List (Fin n)) (D : ℕ)
    (threshold : Fin p → Fin p → ℕ) :
    degreePairThresholdDeletion paths D threshold ⊆ pieceIncidences (splitListVertices paths D) univ := by
  intro cell on
  obtain ⟨⟨a,b⟩, _, inPair⟩ := mem_biUnion.mp on
  obtain ⟨v,marked,rfl⟩ := mem_image.mp inPair
  exact mem_pieceIncidences.mpr ⟨mem_univ _, List.mem_toFinset.mp
    (degreePairThresholdVertices_subset paths D a b (threshold a b) marked)⟩

theorem degreePairThresholdDeletion_card_le (paths : Fin p → List (Fin n)) (D : ℕ)
    (threshold : Fin p → Fin p → ℕ) :
    (degreePairThresholdDeletion paths D threshold).card ≤
      ∑ i ∈ (univ : Finset (Fin p × Fin p)).filter (fun j => j.1 < j.2),
        (degreePairThresholdVertices paths D i.1 i.2 (threshold i.1 i.2)).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

/-- The pair thresholds rule out every live return through a split
vertex, so the standard degree split preserves half-five exclusion
after these deletions. -/
theorem degreePairThresholdRepair_halfFree (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5) (D : ℕ)
    (threshold : Fin p → Fin p → ℕ) :
    HalfBridgeFree (Before (erasePieceIncidences (splitListVertices paths D)
      (degreePairThresholdDeletion paths D threshold))) 5 := by
  apply eraseDegreeBlocks_halfFive_of_no_live_return simple free D
  dsimp only
  intro a b v w x earlier same forward backward
  by_contra apart
  let copies := splitListVertices paths D
  let removed := degreePairThresholdDeletion paths D threshold
  have keptX := mem_erasePieceIncidences.mp forward.1
  have keptV := mem_erasePieceIncidences.mp forward.2.1
  have otherX := mem_erasePieceIncidences.mp backward.2.1
  have otherW := mem_erasePieceIncidences.mp backward.1
  have onPair : (a,b) ∈ (univ : Finset (Fin p × Fin p)).filter (fun j => j.1 < j.2) :=
    mem_filter.mpr ⟨mem_univ _, earlier⟩
  have delete {u : ListVertexBlockIndex paths D}
      (mark : u ∈ degreePairThresholdVertices paths D a b (threshold a b)) :
      (a,u) ∈ removed := mem_biUnion.mpr ⟨(a,b), onPair, mem_image_of_mem _ mark⟩
  by_cases early : (copies a).idxOf x < threshold a b
  · exact keptX.2 (delete (mem_union_left _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨List.mem_toFinset.mpr keptX.1,List.mem_toFinset.mpr otherX.1⟩,early⟩)))
  · have copied := listBefore_of_sublist (splitListVertices_simple paths D a (simple a))
        (erasePieceIncidences_sublist copies removed a) forward
    have later : threshold a b ≤ (copies a).idxOf v :=
      (le_of_not_gt early).trans copied.2.2.le
    have separated : v ∈ separatedDegreePairVertices paths D a b :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr keptV.1,w,List.mem_toFinset.mpr otherW.1,same.symm,(fun equal => apart equal.symm)⟩
    exact keptV.2 (delete (mem_union_right _ (mem_filter.mpr ⟨separated,later⟩)))

private theorem degreeCopies_same_of_fst {paths : Fin p → List (Fin n)} {D : ℕ}
    {i : Fin p} {x y : ListVertexBlockIndex paths D} (hx : x ∈ splitListVertices paths D i)
    (hy : y ∈ splitListVertices paths D i) (same : x.fst = y.fst) : x = y := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  change u.val = v.val at same
  rw [show u = v from Subtype.ext same]

/-- A deletion confined to the earlier row meets a reverse return if
it removes the shared witness or the separated endpoint. -/
def EarlierDegreePairReturnSafe (paths : Fin p → List (Fin n)) (D : ℕ) (a b : Fin p)
    (mask : Finset (ListVertexBlockIndex paths D)) : Prop :=
  let copies := splitListVertices paths D
  ∀ {x v w}, Before copies a x v → Before copies b w x →
    v.fst = w.fst → v ≠ w → x ∈ mask ∨ v ∈ mask

/-- At half cutoff two, any safe deletion confined to the earlier row
contains a threshold deletion for that pair. -/
theorem degreePairThresholdVertices_subset_of_safe_earlier_deletions
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (two : HalfBridgeFree (Before paths) 2) (D : ℕ) {a b : Fin p} (earlier : a < b)
    (mask : Finset (ListVertexBlockIndex paths D))
    (safe : EarlierDegreePairReturnSafe paths D a b mask) :
    ∃ threshold ≤ (paths a).length, degreePairThresholdVertices paths D a b threshold ⊆ mask := by
  classical
  let copies := splitListVertices paths D
  let sep := separatedDegreePairVertices paths D a b
  let live := sep \ mask
  by_cases keepSeparated : live.Nonempty
  · obtain ⟨v,vOn,maximal⟩ := exists_max_image live (fun v => (copies a).idxOf v) keepSeparated
    obtain ⟨vSep,vNot⟩ := mem_sdiff.mp vOn
    obtain ⟨vHere,w,wHere,projectApart,vwApart⟩ := mem_filter.mp vSep
    have bound := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp vHere : v ∈ copies a)
    have equal : (copies a).length = (paths a).length := splitListVertices_length paths D a
    refine ⟨(copies a).idxOf v+1, Nat.succ_le_of_lt (bound.trans_eq equal), ?_⟩
    intro x on
    rcases mem_union.mp on with first | last
    · obtain ⟨common,early⟩ := mem_filter.mp first
      obtain ⟨xHere,xOther⟩ := mem_inter.mp common
      by_contra! xNot
      have different : x ≠ v := by
        intro eq
        subst x
        exact vwApart (degreeCopies_same_of_fst (List.mem_toFinset.mp wHere)
          (List.mem_toFinset.mp xOther) projectApart)
      change (copies a).idxOf x < (copies a).idxOf v+1 at early
      have strict : (copies a).idxOf x < (copies a).idxOf v := by
        have weak : (copies a).idxOf x ≤ (copies a).idxOf v := by omega
        exact weak.lt_of_ne (fun h => different ((List.idxOf_inj (List.mem_toFinset.mp xHere)).mp h))
      have forward : Before copies a x v :=
        ⟨List.mem_toFinset.mp xHere,List.mem_toFinset.mp vHere,strict⟩
      have old := splitListVertices_step (simple a) forward
      have split : w ≠ x := fun eq => listBefore_ne old (projectApart.symm.trans (congrArg Sigma.fst eq)).symm
      obtain back | parallel := listBefore_total (List.mem_toFinset.mp wHere)
        (List.mem_toFinset.mp xOther) split
      · exact (safe forward back projectApart.symm vwApart.symm).elim xNot vNot
      · have oldParallel := splitListVertices_step (simple b) parallel
        exact no_parallel_list_steps two (by decide) earlier.ne old (projectApart ▸ oldParallel)
    · obtain ⟨sepOn,late⟩ := mem_filter.mp last
      by_contra! missing
      exact (not_le_of_gt late) (maximal x (mem_sdiff.mpr ⟨sepOn,missing⟩))
  · refine ⟨0, Nat.zero_le _, ?_⟩
    intro x on
    rcases mem_union.mp on with early | late
    · exact (Nat.not_lt_zero _ (mem_filter.mp early).2).elim
    · by_contra! missing
      exact keepSeparated ⟨x, mem_sdiff.mpr ⟨(mem_filter.mp late).1,missing⟩⟩


theorem EarlierDegreePairReturnSafe.threshold (paths : Fin p → List (Fin n)) (D : ℕ)
    (a b : Fin p) (threshold : ℕ) :
    EarlierDegreePairReturnSafe paths D a b (degreePairThresholdVertices paths D a b threshold) := by
  dsimp only [EarlierDegreePairReturnSafe]
  intro x v w forward backward shared different
  by_cases early : (splitListVertices paths D a).idxOf x < threshold
  · exact Or.inl (mem_union_left _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨List.mem_toFinset.mpr forward.1, List.mem_toFinset.mpr backward.2.1⟩,early⟩))
  · have later : threshold ≤ (splitListVertices paths D a).idxOf v :=
      (le_of_not_gt early).trans forward.2.2.le
    have separated : v ∈ separatedDegreePairVertices paths D a b := mem_filter.mpr
      ⟨List.mem_toFinset.mpr forward.2.1,w,List.mem_toFinset.mpr backward.1,shared.symm,different.symm⟩
    exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨separated,later⟩))

/-- The best threshold minimizes the pairwise deletion cost among all
repairs confined to the earlier row. -/
theorem exists_optimal_degree_pair_threshold {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2) (D : ℕ)
    {a b : Fin p} (earlier : a < b) :
    ∃ t ≤ (paths a).length, EarlierDegreePairReturnSafe paths D a b (degreePairThresholdVertices paths D a b t) ∧
      ∀ mask, EarlierDegreePairReturnSafe paths D a b mask →
        (degreePairThresholdVertices paths D a b t).card ≤ mask.card := by
  let options := range ((paths a).length+1)
  have nonempty : options.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨t,fit,best⟩ := exists_min_image options (fun t => (degreePairThresholdVertices paths D a b t).card) nonempty
  refine ⟨t, Nat.le_of_lt_succ (mem_range.mp fit), EarlierDegreePairReturnSafe.threshold paths D a b t, ?_⟩
  intro mask safe
  obtain ⟨q,bound,contained⟩ := degreePairThresholdVertices_subset_of_safe_earlier_deletions simple two D earlier mask safe
  exact (best q (mem_range.mpr (Nat.lt_succ_of_le bound))).trans (card_le_card contained)

/-- Restrict the vertex support by its weight ratio. Keeping at least
half of the reference mass in the fitting rectangle leaves a strictly
positive margin after both rounded peeling charges. -/
theorem regularization_list_frozen_of_ratio_trim_half_mass {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {n p M k a b : ℕ} {half : Bool}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (safe : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (ratio : a ≤ b) (positive : 0 < b) (vertexCap : a*Fintype.card V ≤ b*n)
    (pathCap : Fintype.card I ≤ p) (length : ∀ i, (paths i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ 4*M/n)
    (mass : (∑ i, (paths i).length) ≤ M)
    (enough : b*M ≤ 2*a*(∑ i, (paths i).length)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let weight v := (occurrences (fun i => (paths i).toFinset) v).card
  have exactMass : (∑ v, weight v) = ∑ i, (paths i).length := by
    simp only [weight, sum_occurrences, List.toFinset_card_of_nodup (simple _)]
  obtain ⟨A,_,fits,kept⟩ := trim_weights_ratio (univ : Finset V) weight ratio
    (by simpa only [card_univ] using vertexCap)
  let R := ∑ i, ((paths i).toFinset ∩ A).card
  have inside : R = ∑ v ∈ A, weight v := by
    have count (i : I) : ((paths i).toFinset ∩ A).card =
        ∑ v ∈ A, if v ∈ paths i then 1 else 0 := by
      rw [← sum_filter]
      have equal : (paths i).toFinset ∩ A = A.filter (fun v => v ∈ paths i) := by
        ext v
        simp [and_comm]
      rw [equal]
      simp
    unfold R
    simp only [count, sum_comm (s := (univ : Finset I)) (t := A)]
    apply sum_congr rfl
    intro v _
    rw [← sum_filter]
    simp [weight, occurrences]
  have halfMass : M ≤ 2*R := by
    rw [exactMass, ← inside] at kept
    apply (Nat.mul_le_mul_left_iff positive).mp
    calc
      _ ≤ 2*a*(∑ i, (paths i).length) := enough
      _ = 2*(a*(∑ i, (paths i).length)) := by ring
      _ ≤ 2*(b*R) := Nat.mul_le_mul_left _ kept
      _ = b*(2*R) := by ring
  have charges {q x : ℕ} (fits : x ≤ q) : 4*(((M-1)/(4*q))*x) ≤ M-1 := calc
    _ ≤ 4*(((M-1)/(4*q))*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fits)
    _ = ((M-1)/(4*q))*(4*q) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
  have room : ((M-1)/(4*n))*A.card+((M-1)/(4*p))*Fintype.card I < R := by
    have vx := charges fits
    have bx := charges pathCap
    have pos := hn.trans_le dense
    omega
  exact regularization_list_frozen_of_positive_rounded_capped_rectangle paths simple safe hn hp dense long
    length degree mass A univ fits (by simpa only [card_univ] using pathCap)
    (by simpa only [card_univ] using room)

/-- With the original length cap already satisfied, keeping two thirds
of the reference mass after threshold repair gives all four frozen caps. -/
theorem regularization_list_frozen_half_five_of_pair_thresholds {M : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (length : ∀ i, (paths i).length ≤ 4*M/p)
    (upper : (∑ i, (paths i).length) ≤ M)
    (threshold : Fin p → Fin p → ℕ)
    (budget : 2*M+3*(degreePairThresholdDeletion paths (4*M/n) threshold).card ≤
      3*(∑ i, (paths i).length)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let raw := splitListVertices paths D
  let deleted := degreePairThresholdDeletion paths D threshold
  let kept := erasePieceIncidences raw deleted
  obtain ⟨positive, extra, _⟩ := four_average_width hn dense
  change 0 < D at positive
  change 3*(M/D) ≤ n at extra
  have vertices := (regularization_list_counts paths simple positive (L := 1) (by decide)).1
  simp only [Fintype.card_fin] at vertices
  change Fintype.card (ListVertexBlockIndex paths D) ≤ n + (∑ i, (paths i).length)/D at vertices
  have divBound := Nat.div_le_div_right (c := D) upper
  have vertexCap : 3*Fintype.card (ListVertexBlockIndex paths D) ≤ 4*n := by omega
  have rawSimple (i) : (raw i).Nodup := splitListVertices_simple paths D i (simple i)
  have keptSimple (i) : (kept i).Nodup := (erasePieceIncidences_sublist raw deleted i).nodup (rawSimple i)
  have keptLength (i) : (kept i).length ≤ 4*M/p :=
    (erasePieceIncidences_sublist raw deleted i).length_le.trans
      ((splitListVertices_length paths D i).trans_le (length i))
  have rawDegree (v : ListVertexBlockIndex paths D) :
      (occurrences (fun i => (raw i).toFinset) v).card ≤ D := by
    rw [show (fun i => (raw i).toFinset) = splitVertices (fun i => (paths i).toFinset) D from
      funext (splitListVertices_toFinset paths D)]
    exact splitVertices_degree _ positive v
  have keptDegree (v : ListVertexBlockIndex paths D) :
      (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    refine (card_le_card ?_).trans (rawDegree v)
    intro i on
    have present := List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp on)
    exact mem_occurrences.mpr (List.mem_toFinset.mpr (mem_erasePieceIncidences.mp present).1)
  have counted := erasePieceIncidences_mass_add_loss rawSimple univ deleted
  have sub : deleted ⊆ pieceIncidences raw univ := degreePairThresholdDeletion_subset paths D threshold
  have rawMass : (∑ i, (raw i).length) = ∑ i, (paths i).length :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  rw [inter_eq_right.mpr sub, rawMass] at counted
  change (∑ i, (kept i).length) + deleted.card = ∑ i, (paths i).length at counted
  change 2*M+3*deleted.card ≤ 3*(∑ i, (paths i).length) at budget
  have keptFree : HalfBridgeFree (Before kept) 5 := degreePairThresholdRepair_halfFree paths simple free D threshold
  exact regularization_list_frozen_of_ratio_trim_half_mass (half := true) (k := 5) (a := 3) (b := 4)
    kept keptSimple keptFree hn hp dense long (by decide) (by decide)
    vertexCap (by simp) keptLength keptDegree (by omega) (by omega)

/-- A global deletion meeting every comparison in its earlier row
contains a union of threshold masks. Shared deletions are counted once. -/
theorem exists_degreePairThresholdDeletion_subset {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2) (D : ℕ)
    (mask : Finset (Fin p × ListVertexBlockIndex paths D))
    (safe : ∀ a b, a < b → EarlierDegreePairReturnSafe paths D a b
      (mask.filter (fun cell => cell.1 = a) |>.image Prod.snd)) :
    ∃ threshold : Fin p → Fin p → ℕ, (∀ a b, threshold a b ≤ (paths a).length) ∧
      degreePairThresholdDeletion paths D threshold ⊆ mask := by
  classical
  have selectable (a b) : ∃ t ≤ (paths a).length, a < b →
      degreePairThresholdVertices paths D a b t ⊆
        (mask.filter (fun cell => cell.1 = a)).image Prod.snd := by
    by_cases ordered : a < b
    · obtain ⟨t,fit,sub⟩ :=
        degreePairThresholdVertices_subset_of_safe_earlier_deletions simple two D ordered _ (safe a b ordered)
      exact ⟨t,fit,fun _ => sub⟩
    · exact ⟨0,Nat.zero_le _,fun edge => (ordered edge).elim⟩
  choose threshold fit sub using selectable
  refine ⟨threshold,fit,?_⟩
  intro cell on
  obtain ⟨⟨a,b⟩,ordered,inPair⟩ := mem_biUnion.mp on
  obtain ⟨v,mark,rfl⟩ := mem_image.mp inPair
  obtain ⟨⟨i,x⟩,belongs,eq⟩ := mem_image.mp (sub a b (mem_filter.mp ordered).2 mark)
  obtain ⟨inMask,rfl⟩ := mem_filter.mp belongs
  exact eq ▸ inMask

/-- The same reference-width threshold test applies to distinct
nonempty input and output. -/
theorem regularization_literal_frozen_half_five_of_pair_thresholds {paths : Fin p → List (Fin n)}
    (distinct : Function.Injective paths) (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (length : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (threshold : Fin p → Fin p → ℕ)
    (budget : let M := ∑ i, (paths i).length
      3*(degreePairThresholdDeletion paths (4*M/n) threshold).card ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,injective,nonempty,simple,safe,kept,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_pair_thresholds (fun i => (valid i).2)
        free hn hp dense long length le_rfl threshold (by dsimp only at budget ⊢; omega))
  exact ⟨v,vFit,q,qFit,rows,injective,fun i => ⟨nonempty i,simple i⟩,safe,kept,upper,caps⟩

namespace SourceAudit

/-- Two reversed five-vertex rows, with three singleton occurrences
at each nonzero vertex between them. -/
def pairThresholdExample (i : Fin 14) : List (Fin 22) :=
  ![[0,1,2,3,4],[1],[1],[1],[2],[2],[2],[3],[3],[3],[4],[4],[4],[4,3,2,1,0]] i

private instance (i : Fin 14) (x y : Fin 22) : Decidable (Before pairThresholdExample i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 30000 in
private theorem pairThresholdExample_step_row (i : Fin 14) (x y : Fin 22)
    (step : Before pairThresholdExample i x y) : i = 0 ∨ i = 13 := by
  revert i x y
  decide +kernel

set_option maxRecDepth 30000 in
private theorem pairThresholdExample_no_parallel (x y : Fin 22) :
    ¬(Before pairThresholdExample 0 x y ∧ Before pairThresholdExample 13 x y) := by
  revert x y
  decide +kernel

theorem pairThresholdExample_halfFree (k : ℕ) : HalfBridgeFree (Before pairThresholdExample) k := by
  intro d _ b _
  have river := pairThresholdExample_step_row _ _ _ b.riverStep
  have arcs (i : Fin (d+1)) := pairThresholdExample_step_row _ _ _ (b.arcStep i)
  have uniqueArc (i j : Fin (d+1)) : b.arc i = b.arc j := by
    rcases arcs i with hi | hi <;> rcases arcs j with hj | hj
    · exact hi.trans hj.symm
    · rcases river with h | h
      · exact (b.river_ne_arc i (h.trans hi.symm)).elim
      · exact (b.river_ne_arc j (h.trans hj.symm)).elim
    · rcases river with h | h
      · exact (b.river_ne_arc j (h.trans hj.symm)).elim
      · exact (b.river_ne_arc i (h.trans hi.symm)).elim
    · exact hi.trans hj.symm
  cases d with
  | zero =>
    have first := b.arcStep 0
    change Before pairThresholdExample (b.arc 0) (b.vertex 0) (b.vertex (Fin.last 1)) at first
    rcases river with h | h
    · have other := (arcs 0).resolve_left (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact pairThresholdExample_no_parallel _ _ ⟨h ▸ b.riverStep,other ▸ first⟩
    · have other := (arcs 0).resolve_right (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact pairThresholdExample_no_parallel _ _ ⟨other ▸ first,h ▸ b.riverStep⟩
  | succ d =>
    let j : Fin (d+1+1) := ⟨1,by omega⟩
    have equal := congrArg Fin.val (b.distinctArcs (uniqueArc 0 j))
    change (0 : ℕ) = 1 at equal
    omega

private def pairThresholdExampleChoice (a b : Fin 14) : ℕ :=
  if b = 13 then if a = 0 then 5 else 1 else 0

private def pairThresholdExampleWitness : ListVertexBlockIndex pairThresholdExample 4 :=
  ⟨0,⟨0,by decide +kernel⟩⟩

set_option maxRecDepth 30000 in
theorem pairThresholdExample_deletion :
    degreePairThresholdDeletion pairThresholdExample 4 pairThresholdExampleChoice =
      {(0,pairThresholdExampleWitness)} := by
  decide +kernel

set_option maxRecDepth 30000 in
/-- The example uses width four at the original averages and the
threshold deletion keeps all but the one shared witness. -/
theorem pairThresholdExample_frozen_cleaning :
    ∃ v ≤ 22, ∃ q ≤ 14, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      22 ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ 22 ∧ frozenListCaps 22 14 22 clean := by
  have mass : (∑ i, (pairThresholdExample i).length) = 22 := by decide +kernel
  have simple : ∀ i, (pairThresholdExample i).Nodup := by decide +kernel
  have length : ∀ i, (pairThresholdExample i).length ≤ 4*22/14 := by decide +kernel
  refine regularization_list_frozen_half_five_of_pair_thresholds (M := 22) simple
    (pairThresholdExample_halfFree 5) (by decide) (by decide) (by decide) (by decide) length mass.le
    pairThresholdExampleChoice ?_
  rw [mass]
  change 44+3*(degreePairThresholdDeletion pairThresholdExample 4 pairThresholdExampleChoice).card ≤ 66
  rw [pairThresholdExample_deletion]
  decide +kernel

private def pairThresholdExampleEndpoint (c : Fin 4) (side : Fin 2) :
    ListVertexBlockIndex pairThresholdExample 4 :=
  ⟨⟨c.val+1,by omega⟩,⟨side.val,by fin_cases c <;> fin_cases side <;> decide +kernel⟩⟩

private instance (a b : Fin 14 × ListVertexBlockIndex pairThresholdExample 4) :
    Decidable (OppositeDegreeCutConflict pairThresholdExample 4 a b) := by
  unfold OppositeDegreeCutConflict LaterReversePartner
  infer_instance

set_option maxRecDepth 30000 in
private theorem pairThresholdExample_edge (c : Fin 4) :
    OppositeDegreeCutConflict pairThresholdExample 4
      (0,pairThresholdExampleEndpoint c 0) (13,pairThresholdExampleEndpoint c 1) := by
  fin_cases c <;> decide +kernel

/-- Any cover confined to the two separated endpoints of each of
the four reverse comparisons needs at least four incidences. -/
theorem pairThresholdExample_endpoint_cover_lower_bound
    (cover : Finset (Fin 14 × ListVertexBlockIndex pairThresholdExample 4))
    (hits : ∀ {a b}, OppositeDegreeCutConflict pairThresholdExample 4 a b →
      a ∈ cover ∨ b ∈ cover) : 4 ≤ cover.card := by
  let chooseEnd (c : Fin 4) : Fin 14 × ListVertexBlockIndex pairThresholdExample 4 := if (0,pairThresholdExampleEndpoint c 0) ∈ cover then
    (0,pairThresholdExampleEndpoint c 0) else (13,pairThresholdExampleEndpoint c 1)
  have lands (c : Fin 4) : chooseEnd c ∈ cover := by
    unfold chooseEnd
    split
    · assumption
    · rename_i other
      exact (hits (pairThresholdExample_edge c)).resolve_left other
  have projects (c : Fin 4) : (chooseEnd c).2.fst.val = c.val+1 := by
    unfold chooseEnd
    split <;> rfl
  have injective : Function.Injective chooseEnd := by
    intro a b equal
    have values := congrArg (fun (z : Fin 14 × ListVertexBlockIndex pairThresholdExample 4) => z.2.fst.val) equal
    rw [projects,projects] at values
    exact Fin.ext (by omega)
  have count : (univ : Finset (Fin 4)).card ≤ cover.card :=
    card_le_card_of_injOn chooseEnd (fun c _ => lands c) injective.injOn
  simpa using count

end SourceAudit

end OnlineReachabilityPreservers
