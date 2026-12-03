import OnlineReachabilityPreservers.HalfSixJointPatternCount

/-! Many mixed rectangle unions can be repaired by a single deletion. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- One increasing row and one oppositely ordered leaf through zero for each
positive vertex. The leaves arrive in increasing order. -/
def mixedRectangleStarRows {m : ℕ} (row : Fin (m+1)) : List (Fin (m+1)) :=
  if row = 0 then List.finRange (m+1) else [row, 0]

private theorem star_center_step {m : ℕ} {u v : Fin (m+1)}
    (h : Before mixedRectangleStarRows 0 u v) : u < v := by
  simpa only [mixedRectangleStarRows, ite_eq_left rfl, ite_true, List.idxOf_finRange, Fin.lt_def] using h.2.2

private theorem star_leaf_step {m : ℕ} {r u v : Fin (m+1)} (leaf : r ≠ 0)
    (step : Before mixedRectangleStarRows r u v) : u = r ∧ v = 0 := by
  by_cases ur : u = r <;> by_cases vr : v = r <;>
    by_cases uz : u = 0 <;> by_cases vz : v = 0 <;>
    simp_all [SourceAudit.BeforeIn, mixedRectangleStarRows]

theorem mixedRectangleStarRows_halfFree (m cutoff : ℕ) :
    HalfBridgeFree (Before (@mixedRectangleStarRows m)) cutoff := by
  intro d _ b early
  have rLeaf : b.river ≠ 0 := by intro h; simp [h] at early
  obtain ⟨source, finish⟩ := star_leaf_step rLeaf b.riverStep
  have firstCenter : b.arc 0 = 0 := by
    by_contra leaf
    have first := (star_leaf_step leaf (b.arcStep 0)).1
    exact b.river_ne_arc 0 (source.symm.trans first)
  have rising : b.vertex 0 < b.vertex (0 : Fin (d+1)).succ :=
    star_center_step (firstCenter ▸ b.arcStep 0)
  cases d with
  | zero =>
    exact not_lt_zero (finish ▸ rising)
  | succ d =>
    let second : Fin (d+2) := ⟨1, by omega⟩
    have two : (0 : Fin (d+2)) ≠ second := by
      intro eq
      have val := congrArg Fin.val eq
      change 0 = 1 at val
      omega
    have secondLeaf : b.arc second ≠ 0 := fun eq => two (b.distinctArcs (firstCenter.trans eq.symm))
    obtain ⟨secondSource, secondFinish⟩ := star_leaf_step secondLeaf (b.arcStep second)
    have terminalEq := b.distinctVertices (secondFinish.trans finish.symm)
    have val := congrArg Fin.val terminalEq
    change 2 = d + 2 at val
    have small : d = 0 := by omega
    subst d
    change b.arc second < b.river at early
    change b.vertex 0 < b.vertex second.castSucc at rising
    rw [secondSource, source] at rising
    exact (not_lt_of_gt early) rising

private theorem star_center_mem {m : ℕ} (v : Fin (m+1)) :
    v ∈ mixedRectangleStarRows 0 := by
  simp [mixedRectangleStarRows]

private theorem star_leaf_mem {m : ℕ} {r v : Fin (m+1)} (leaf : r ≠ 0) :
    v ∈ mixedRectangleStarRows r ↔ v = r ∨ v = 0 := by
  simp [mixedRectangleStarRows, leaf]

private theorem star_mass (m : ℕ) :
    (∑ i : Fin (m+1), (mixedRectangleStarRows i).length) = 3*m+1 := by
  let ground : Finset (Fin (m+1)) := univ
  change (∑ i ∈ ground, (mixedRectangleStarRows i).length) = _
  have center : (mixedRectangleStarRows (0 : Fin (m+1))).length = m+1 := by simp [mixedRectangleStarRows]
  have leaves : (∑ i ∈ ground.erase 0, (mixedRectangleStarRows i).length) = m*2 := by
    rw [sum_const_nat (m := 2) (fun i on => by simp [mixedRectangleStarRows, (mem_erase.mp on).1])]
    simp [ground]
  rw [← sum_erase_add ground _ (show (0 : Fin (m+1)) ∈ ground from mem_univ _), leaves, center]
  omega

private def starPairCells {m : ℕ} (leafs : Finset (Fin (m+1))) : Finset (Fin (m+1) × Fin (m+1)) :=
  insert (0,0) (leafs.biUnion fun i => {(0,i), (i,0), (i,i)})

private theorem starPairCells_diagonal {m : ℕ} {leafs : Finset (Fin (m+1))} {v : Fin (m+1)}
    (positive : v ≠ 0) : (v,v) ∈ starPairCells leafs ↔ v ∈ leafs := by
  constructor
  · intro hv
    have on := (mem_insert.mp hv).resolve_left (fun h => positive (congrArg Prod.fst h))
    obtain ⟨i, h, on⟩ := mem_biUnion.mp on
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at on
    rcases on with ⟨first, _⟩ | ⟨_, last⟩ | ⟨rfl, _⟩
    · exact (positive first).elim
    · exact (positive last).elim
    · exact h
  · exact fun on => mem_insert_of_mem (mem_biUnion.mpr ⟨v, on, by simp⟩)

private theorem starPairCells_eq_union {m : ℕ} (i j : Fin (m+1)) :
    starPairCells {i,j} = commonVertexPairRectangle 0 i 0 i ∪ commonVertexPairRectangle 0 j 0 j := by
  apply Finset.ext
  intro val
  obtain ⟨r,v⟩ := val
  have rect (a : Fin (m+1)) : (r,v) ∈ commonVertexPairRectangle 0 a 0 a ↔
      (r = 0 ∨ r = a) ∧ (v = 0 ∨ v = a) := by
    constructor
    · intro h
      simpa only [mem_insert, mem_singleton] using mem_product.mp h
    · intro h
      exact mem_product.mpr (by simpa only [mem_insert, mem_singleton] using h)
  change (r,v) ∈ insert (0,0) (({i,j} : Finset (Fin (m+1))).biUnion
    (fun a => {(0,a),(a,0),(a,a)})) ↔ (r,v) ∈ _ ∪ _
  simp only [mem_insert, mem_singleton, mem_biUnion, mem_union, rect, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨a,ha,on⟩)
    · exact Or.inl ⟨Or.inl rfl,Or.inl rfl⟩
    rcases ha with rfl | rfl
    · left; tauto
    · right; tauto
  · rintro (h | h)
    · rcases h with ⟨hr | hr, hv | hv⟩
      · exact Or.inl ⟨hr,hv⟩
      · exact Or.inr ⟨i,Or.inl rfl,Or.inl ⟨hr,hv⟩⟩
      · exact Or.inr ⟨i,Or.inl rfl,Or.inr (Or.inl ⟨hr,hv⟩)⟩
      · exact Or.inr ⟨i,Or.inl rfl,Or.inr (Or.inr ⟨hr,hv⟩)⟩
    · rcases h with ⟨hr | hr, hv | hv⟩
      · exact Or.inl ⟨hr,hv⟩
      · exact Or.inr ⟨j,Or.inr rfl,Or.inl ⟨hr,hv⟩⟩
      · exact Or.inr ⟨j,Or.inr rfl,Or.inr (Or.inl ⟨hr,hv⟩)⟩
      · exact Or.inr ⟨j,Or.inr rfl,Or.inr (Or.inr ⟨hr,hv⟩)⟩

theorem mixedRectangleStarRows_choose_le_jointRepairPatterns (m : ℕ) :
    m.choose 2 ≤ (jointRepairPatterns (@mixedRectangleStarRows m)).card := by
  classical
  let leaves : Finset (Fin (m+1)) := univ.erase 0
  let pairs := leaves.powersetCard 2
  have nozero {xs : Finset (Fin (m+1))} (on : xs ∈ pairs) {v : Fin (m+1)} (hv : v ∈ xs) : v ≠ 0 :=
    (mem_erase.mp ((mem_powersetCard.mp on).1 hv)).1
  have inj : Set.InjOn starPairCells (pairs : Set (Finset (Fin (m+1)))) := by
    intro xs hx ys hy eq
    exact Finset.Subset.antisymm (fun v hv =>
      (starPairCells_diagonal (nozero hx hv)).mp (eq ▸ (starPairCells_diagonal (nozero hx hv)).mpr hv))
      (fun v hv => (starPairCells_diagonal (nozero hy hv)).mp
        (eq.symm ▸ (starPairCells_diagonal (nozero hy hv)).mpr hv))
  have inside : pairs.image starPairCells ⊆ jointRepairPatterns (@mixedRectangleStarRows m) := by
    intro cells member
    obtain ⟨xs, hx, rfl⟩ := mem_image.mp member
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hx).2
    have iPos := nozero hx (mem_insert_self i {(j)})
    have jPos := nozero hx (mem_insert_of_mem (mem_singleton_self j))
    rw [starPairCells_eq_union]
    have ilo := star_leaf_mem (v := 0) iPos |>.mpr (Or.inr rfl)
    have ili := star_leaf_mem (v := i) iPos |>.mpr (Or.inl rfl)
    have jlo := star_leaf_mem (v := 0) jPos |>.mpr (Or.inr rfl)
    have jlj := star_leaf_mem (v := j) jPos |>.mpr (Or.inl rfl)
    exact mixedRectangleUnion_mem_jointRepairPatterns iPos.symm jPos.symm ij iPos.symm jPos.symm ij
      (star_center_mem 0) ilo jlo (star_center_mem i) ili (star_center_mem j) jlj
  have count := card_le_card inside
  rw [card_image_of_injOn inj, card_powersetCard] at count
  simpa [pairs, leaves] using count

private theorem star_leaf_unique_common {m : ℕ} {i j v : Fin (m+1)} (hi : i ≠ 0) (hj : j ≠ 0)
    (ij : i ≠ j) (iv : v ∈ mixedRectangleStarRows i) (jv : v ∈ mixedRectangleStarRows j) :
    v = 0 := by
  rcases (star_leaf_mem hi).mp iv with equal | equal
  · exact ((star_leaf_mem hj).mp jv).resolve_left (fun other => ij (equal.symm.trans other))
  · exact equal

private theorem star_center_mask_hits {m : ℕ} :
    HitsMixedRectangleUnions (@mixedRectangleStarRows m) {(0,0)} := by
  intro i j k x y z ij ik jk xy xz _ xi xj xk yi yj zi zk
  have center : i = 0 := by
    by_contra hi
    by_cases hj : j = 0
    · have hk : k ≠ 0 := fun same => jk (hj.trans same.symm)
      exact xz ((star_leaf_unique_common hi hk ik xi xk).trans
        (star_leaf_unique_common hi hk ik zi zk).symm)
    · exact xy ((star_leaf_unique_common hi hj ij xi xj).trans
        (star_leaf_unique_common hi hj ij yi yj).symm)
  subst i
  have zero := star_leaf_unique_common ij.symm ik.symm jk xj xk
  subst x
  exact ⟨(0,0), mem_inter.mpr ⟨mem_union_left _ (mem_product.mpr ⟨by simp, by simp⟩), by simp⟩⟩

private theorem star_triangle_empty {m : ℕ} :
    IsEmpty (DirectedRowTriangle (@mixedRectangleStarRows m)) := by
  refine ⟨fun triangle => ?_⟩
  have obstruction (j : Fin 3) (leaf : triangle.row j ≠ 0) : False := by
    obtain ⟨start, finish⟩ := star_leaf_step leaf (triangle.step j)
    have nextCenter : triangle.row (j+1) = 0 := by
      by_contra nextLeaf
      exact nextLeaf ((star_leaf_step nextLeaf (triangle.step (j+1))).1.symm.trans finish)
    have previousLeaf : triangle.row (j+2) ≠ 0 := by
      intro eq
      exact (by fin_cases j <;> decide : j+2 ≠ j+1) (triangle.distinctRows (eq.trans nextCenter.symm))
    have previousEnd := (star_leaf_step previousLeaf (triangle.step (j+2))).2
    have around : j+2+1 = j := by fin_cases j <;> decide
    rw [around, start] at previousEnd
    exact leaf previousEnd
  by_cases center : triangle.row 0 = 0
  · exact obstruction 1 (fun eq => (by decide : (1 : Fin 3) ≠ 0)
      (triangle.distinctRows (eq.trans center.symm)))
  · exact obstruction 0 center

/-- There may be quadratically many distinct mixed unions of incidence sets,
all of which are covered by one occupied deletion. -/
theorem mixedRectangleStarRows_joint_cover (m cutoff : ℕ) :
    let paths := @mixedRectangleStarRows m
    let deleted : Finset (Fin (m+1) × Fin (m+1)) := {(0,0)}
    HalfBridgeFree (Before paths) cutoff ∧ (∀ i, (paths i).Nodup) ∧
      (∑ i, (paths i).length) = 3*m+1 ∧ m.choose 2 ≤ (jointRepairPatterns paths).card ∧
      (pieceIncidences paths univ ∩ deleted).card = 1 ∧
      HitsMixedRectangleUnions paths deleted ∧ HalfSixIntervalTriangleIncidenceCover paths deleted := by
  refine ⟨mixedRectangleStarRows_halfFree m cutoff, ?_, star_mass m,
    mixedRectangleStarRows_choose_le_jointRepairPatterns m, ?_, star_center_mask_hits, ?_, ?_⟩
  · intro i
    by_cases zero : i = 0
    · simpa only [mixedRectangleStarRows, ite_eq_left zero] using List.nodup_finRange (m+1)
    · simp [mixedRectangleStarRows, zero]
  · have on : (0,0) ∈ pieceIncidences (@mixedRectangleStarRows m) univ :=
      mem_pieceIncidences.mpr ⟨mem_univ _, star_center_mem 0⟩
    simp [on]
  · intro v pattern
    exact (star_triangle_empty.false (DirectedRowTriangle.ofTerminalPattern pattern)).elim
  · intro _ cycle
    exact (star_triangle_empty.false cycle).elim

/-- No constant multiple of the input mass bounds the raw pattern count
on all families admitting even a one-incidence joint cover. -/
theorem exists_half_free_single_deletion_with_many_joint_patterns (factor cutoff : ℕ) :
    ∃ m, let paths := @mixedRectangleStarRows m
      let deleted : Finset (Fin (m+1) × Fin (m+1)) := {(0,0)}
      HalfBridgeFree (Before paths) cutoff ∧ (∀ i, (paths i).Nodup) ∧
        factor * (∑ i, (paths i).length) < (jointRepairPatterns paths).card ∧
        (pieceIncidences paths univ ∩ deleted).card = 1 ∧
        HitsMixedRectangleUnions paths deleted ∧ HalfSixIntervalTriangleIncidenceCover paths deleted := by
  let m := 8*factor+8
  obtain ⟨free, simple, mass, count, charge, mixed, interval⟩ := mixedRectangleStarRows_joint_cover m cutoff
  refine ⟨m, free, simple, ?_, charge, mixed, interval⟩
  rw [mass]
  apply lt_of_lt_of_le _ count
  rw [Nat.choose_two_right]
  have pred : m-1 = 8*factor+7 := by dsimp [m]
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [pred]
  dsimp [m]
  nlinarith

/-- The star families have no interval patterns at all. Their mixed
rectangle unions should not be charged to a pre-pruning interval cover. -/
theorem mixedRectangleStarRows_interval_patterns_empty (m : ℕ) :
    halfSixIntervalRepairPatterns (@mixedRectangleStarRows m) = ∅ := by
  have interval : HalfSixIntervalTriangleIncidenceCover (@mixedRectangleStarRows m) ∅ := by
    constructor
    · intro v pattern
      exact (star_triangle_empty.false (DirectedRowTriangle.ofTerminalPattern pattern)).elim
    · intro _ cycle
      exact (star_triangle_empty.false cycle).elim
  have hits := (hits_halfSixIntervalRepairPatterns_iff (@mixedRectangleStarRows m) ∅).mpr interval
  exact eq_empty_iff_forall_notMem.mpr (fun edge on => by simpa using hits edge on)

/-- Restricting the count to interval patterns changes the applicability
of the bound by an unbounded factor, even for simple half-free rows. -/
theorem exists_half_free_empty_interval_patterns_with_many_joint_patterns (factor cutoff : ℕ) :
    ∃ m, let paths := @mixedRectangleStarRows m
      HalfBridgeFree (Before paths) cutoff ∧ (∀ i, (paths i).Nodup) ∧
      factor * (∑ i, (paths i).length) < (jointRepairPatterns paths).card ∧
      halfSixIntervalRepairPatterns paths = ∅ := by
  obtain ⟨m, free, simple, many, _, _⟩ :=
    exists_half_free_single_deletion_with_many_joint_patterns factor cutoff
  exact ⟨m, free, simple, many, mixedRectangleStarRows_interval_patterns_empty m⟩

end OnlineReachabilityPreservers
