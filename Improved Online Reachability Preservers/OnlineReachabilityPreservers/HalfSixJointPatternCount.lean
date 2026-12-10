import OnlineReachabilityPreservers.HalfSixMixedRectangleCover
import OnlineReachabilityPreservers.HalfBridgeArrivalRepair

/-! Count distinct sets of incidences that a common half-six cover must hit. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The overlap-first construction for a finite family with each edge of size at least
`extra + 1`. -/
theorem finite_hitting_set_card {A : Type*} [DecidableEq A] (extra : ℕ)
    (ground : Finset A) (family : Finset (Finset A))
    (within : ∀ edge ∈ family, edge ⊆ ground)
    (sizes : ∀ edge ∈ family, extra + 1 ≤ edge.card) :
    ∃ chosen ⊆ ground, (∀ edge ∈ family, (edge ∩ chosen).Nonempty) ∧
      (2 * extra + 1) * chosen.card ≤ extra * family.card + ground.card := by
  classical
  induction size : family.card using Nat.strong_induction_on generalizing family ground with
  | h size ih =>
    by_cases overlap : ∃ a ∈ family, ∃ b ∈ family, a ≠ b ∧ ¬ Disjoint a b
    · obtain ⟨a, ha, b, hb, hab, common⟩ := overlap
      obtain ⟨x, hxa, hxb⟩ := not_disjoint_iff.mp common
      have xIn := within a ha hxa
      let rest := family.filter fun edge => x ∉ edge
      have fitted : rest ⊆ (family.erase a).erase b := by
        intro edge member
        obtain ⟨edgeIn, avoids⟩ := mem_filter.mp member
        have neA : edge ≠ a := by rintro rfl; exact avoids hxa
        have neB : edge ≠ b := by rintro rfl; exact avoids hxb
        exact mem_erase.mpr ⟨neB, mem_erase.mpr ⟨neA, edgeIn⟩⟩
      have bStill : b ∈ family.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      have nA := card_erase_add_one ha
      have nB := card_erase_add_one bStill
      have nX := card_erase_add_one xIn
      have fewer : rest.card + 2 ≤ family.card := by
        have smaller := card_le_card fitted
        omega
      obtain ⟨chosen, supported, hits, count⟩ := ih rest.card (by omega) (ground.erase x) rest
        (fun edge member z zIn => mem_erase.mpr ⟨fun same => (mem_filter.mp member).2 (same ▸ zIn),
          within edge (mem_filter.mp member).1 zIn⟩)
        (fun edge member => sizes edge (mem_filter.mp member).1) rfl
      have fresh : x ∉ chosen := fun member => (mem_erase.mp (supported member)).1 rfl
      refine ⟨insert x chosen, insert_subset_iff.mpr ⟨xIn, supported.trans (erase_subset _ _)⟩, ?_, ?_⟩
      · intro edge member
        by_cases carries : x ∈ edge
        · exact ⟨x, mem_inter.mpr ⟨carries, mem_insert_self _ _⟩⟩
        · obtain ⟨y, hit⟩ := hits edge (mem_filter.mpr ⟨member, carries⟩)
          exact ⟨y, mem_inter.mpr ⟨(mem_inter.mp hit).1, mem_insert_of_mem (mem_inter.mp hit).2⟩⟩
      · rw [card_insert_of_notMem fresh]
        calc
          (2 * extra + 1) * (chosen.card + 1)
              ≤ extra * rest.card + (ground.erase x).card + (2 * extra + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                exact Nat.add_le_add_right count _
          _ = extra * (rest.card + 2) + ground.card := by rw [← nX]; ring
          _ ≤ extra * family.card + ground.card :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ fewer) _
          _ = _ := by rw [size]
    · have apart : (family : Set (Finset A)).PairwiseDisjoint id := by
        intro a ha b hb ne
        by_contra bad
        exact overlap ⟨a, ha, b, hb, ne, bad⟩
      have packed : family.biUnion id ⊆ ground := by
        intro x member
        obtain ⟨edge, edgeIn, point⟩ := mem_biUnion.mp member
        exact within edge edgeIn point
      have bound : (extra + 1) * family.card ≤ ground.card := calc
        _ = ∑ _ ∈ family, (extra + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ edge ∈ family, (id edge).card := sum_le_sum sizes
        _ = (family.biUnion id).card := (card_biUnion apart).symm
        _ ≤ ground.card := card_le_card packed
      have nonempty (edge : family) : edge.val.Nonempty := card_pos.mp (by
        have edgeSize := sizes edge.val edge.property
        omega)
      let select (edge : family) := (nonempty edge).choose
      let chosen := (univ : Finset family).image select
      have membership (edge : family) : select edge ∈ edge.val := (nonempty edge).choose_spec
      have chosenSize : chosen.card ≤ family.card := by
        simpa only [card_univ, Fintype.card_coe] using
          (card_image_le : ((univ : Finset family).image select).card ≤ (univ : Finset family).card)
      refine ⟨chosen, ?_, ?_, ?_⟩
      · intro x contained
        obtain ⟨edge, _, rfl⟩ := mem_image.mp contained
        exact within _ edge.property (membership edge)
      · intro edge edgeIn
        let label : family := ⟨edge, edgeIn⟩
        exact ⟨select label, mem_inter.mpr ⟨membership label, mem_image.mpr ⟨label, mem_univ _, rfl⟩⟩⟩
      · calc
          (2 * extra + 1) * chosen.card ≤ (2 * extra + 1) * family.card :=
            Nat.mul_le_mul_left _ chosenSize
          _ = extra * family.card + (extra + 1) * family.card := by ring
          _ ≤ extra * family.card + ground.card := Nat.add_le_add_left bound _
          _ = _ := by rw [size]

private theorem bridge_corner_card {I V : Type*} [DecidableEq I] [DecidableEq V]
    {before : I → V → V → Prop} (b : Bridge before 1) : b.cornerIncidences.card = 6 := by
  let corners (i : Fin 2) : Finset (I × V) :=
    {(b.arc i, b.vertex i.castSucc), (b.arc i, b.vertex i.succ)}
  have row {i a} (member : a ∈ corners i) : a.1 = b.arc i := by
    simp only [corners, mem_insert, mem_singleton] at member
    rcases member with rfl | rfl <;> rfl
  have pairSize (i) : (corners i).card = 2 := card_pair (by
    intro same
    have equal := b.distinctVertices (congrArg Prod.snd same)
    exact (by fin_cases i <;> decide : i.castSucc ≠ i.succ) equal)
  have apart : ((univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint corners := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun a ai aj =>
      ne (b.distinctArcs ((row ai).symm.trans (row aj)))
  let arcs := univ.biUnion corners
  have count : arcs.card = 4 := by simp [arcs, card_biUnion apart, pairSize]
  have riverFresh (v) : (b.river, v) ∉ arcs := by
    intro member
    obtain ⟨i, _, on⟩ := mem_biUnion.mp member
    exact b.river_ne_arc i (row on)
  have endpoints : (b.river, b.vertex 0) ≠ (b.river, b.vertex (Fin.last 2)) := by
    intro same
    exact (by decide : (0 : Fin 3) ≠ Fin.last 2) (b.distinctVertices (congrArg Prod.snd same))
  change (insert (b.river, b.vertex 0) (insert (b.river, b.vertex (Fin.last 2)) arcs)).card = 6
  have fresh : (b.river, b.vertex 0) ∉ insert (b.river, b.vertex (Fin.last 2)) arcs := by
    intro member
    exact (mem_insert.mp member).elim endpoints (riverFresh _)
  rw [card_insert_of_notMem fresh, card_insert_of_notMem (riverFresh _), count]

private theorem bridge_corner_support {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) : b.cornerIncidences ⊆ pieceIncidences paths univ := by
  intro a member
  rcases mem_insert.mp member with rfl | rest
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, b.riverStep.1⟩
  rcases mem_insert.mp rest with rfl | arcs
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, b.riverStep.2.1⟩
  obtain ⟨i, _, on⟩ := mem_biUnion.mp arcs
  rcases mem_insert.mp on with rfl | last
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, (b.arcStep i).1⟩
  obtain rfl := mem_singleton.mp last
  exact mem_pieceIncidences.mpr ⟨mem_univ _, (b.arcStep i).2.1⟩

private theorem bridge_avoids_iff_disjoint {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) (deleted : Finset (Fin p × Fin n)) :
    b.AvoidsDeletedIncidences deleted ↔ Disjoint b.cornerIncidences deleted := by
  simp only [Bridge.AvoidsDeletedIncidences, Bridge.cornerIncidences,
    Finset.disjoint_left, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨start, finish⟩, arc⟩ _ (rfl | rfl | ⟨i, h | h⟩)
    · exact start
    · exact finish
    · exact h ▸ (arc i).1
    · exact h ▸ (arc i).2
  · intro avoids
    exact ⟨⟨avoids (Or.inl rfl), avoids (Or.inr (Or.inl rfl))⟩, fun i =>
      ⟨avoids (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)), avoids (Or.inr (Or.inr ⟨i, Or.inr rfl⟩))⟩⟩

private def DirectedRowTriangle.cornerIncidences {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) : Finset (Fin p × Fin n) :=
  univ.biUnion fun i : Fin 3 => {(cycle.row i, cycle.vertex i), (cycle.row i, cycle.vertex (i+1))}


private theorem cycle_corner_card {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) : cycle.cornerIncidences.card = 6 := by
  let corners (i : Fin 3) : Finset (Fin p × Fin n) :=
    {(cycle.row i, cycle.vertex i), (cycle.row i, cycle.vertex (i + 1))}
  have row {i a} (on : a ∈ corners i) : a.1 = cycle.row i := by
    simp only [corners, mem_insert, mem_singleton] at on
    rcases on with rfl | rfl <;> rfl
  have size (i : Fin 3) : (corners i).card = 2 :=
    card_pair (fun equal => listBefore_ne (cycle.step i) (congrArg Prod.snd equal))
  have apart : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint corners := by
    intro i _ j _ different
    exact Finset.disjoint_left.mpr (fun a left right =>
      different (cycle.distinctRows ((row left).symm.trans (row right))))
  change (univ.biUnion corners).card = 6
  simp [card_biUnion apart, size]

private theorem cycle_corner_support {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) : cycle.cornerIncidences ⊆ pieceIncidences paths univ := by
  intro a member
  obtain ⟨i, _, on⟩ := mem_biUnion.mp member
  rcases mem_insert.mp on with rfl | last
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, (cycle.step i).1⟩
  obtain rfl := mem_singleton.mp last
  exact mem_pieceIncidences.mpr ⟨mem_univ _, (cycle.step i).2.1⟩

private theorem cycle_avoids_iff_disjoint {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) (deleted : Finset (Fin p × Fin n)) :
    cycle.AvoidsDeletedIncidences deleted ↔ Disjoint cycle.cornerIncidences deleted := by
  simp only [DirectedRowTriangle.AvoidsDeletedIncidences, DirectedRowTriangle.cornerIncidences,
    Finset.disjoint_left, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro avoids _ ⟨i, h | h⟩
    · exact h ▸ (avoids i).1
    · exact h ▸ (avoids i).2
  · intro avoids i
    exact ⟨avoids ⟨i, Or.inl rfl⟩, avoids ⟨i, Or.inr rfl⟩⟩

private theorem mixed_rectangle_union_card {n p : ℕ} {i j k : Fin p} {x y z : Fin n}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (commonVertexPairRectangle i j x y ∪ commonVertexPairRectangle i k x z).card = 7 := by
  let a := commonVertexPairRectangle i j x y
  let b := commonVertexPairRectangle i k x z
  have cardA : a.card = 4 := by simp [a, commonVertexPairRectangle, ij, xy]
  have cardB : b.card = 4 := by simp [b, commonVertexPairRectangle, ik, xz]
  have inter : a ∩ b = {(i, x)} := by
    apply Finset.ext
    intro cell
    obtain ⟨r, c⟩ := cell
    refine ⟨fun on => ?_, fun on => ?_⟩
    · obtain ⟨onA, onB⟩ := mem_inter.mp on
      obtain ⟨ra, ca⟩ := mem_product.mp onA
      obtain ⟨rb, cb⟩ := mem_product.mp onB
      simp only [mem_insert, mem_singleton] at ra ca rb cb
      apply mem_singleton.mpr
      have hr : r = i := by
        rcases ra with same | left
        · exact same
        rcases rb with same | right
        · exact same
        exact (jk (left.symm.trans right)).elim
      have hc : c = x := by
        rcases ca with same | left
        · exact same
        rcases cb with same | right
        · exact same
        exact (yz (left.symm.trans right)).elim
      exact Prod.ext hr hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton.mp on)
      exact mem_inter.mpr ⟨mem_product.mpr ⟨by simp, by simp⟩,
        mem_product.mpr ⟨by simp, by simp⟩⟩
  change (a ∪ b).card = 7
  have count := card_union_add_card_inter a b
  rw [inter, card_singleton, cardA, cardB] at count
  omega

private def IsHalfSixIntervalRepairSupport {n p : ℕ} (paths : Fin p → List (Fin n))
    (accept : Finset (Fin p × Fin n) → Finset (Fin p × Fin n) → Prop) : Prop :=
  (∃ (v : Fin n) (pattern : HalfSixTerminalPattern paths v), pattern.cycle 2 < pattern.cycle 0 ∧
      accept pattern.triangle.cornerIncidences
        (DirectedRowTriangle.ofTerminalPattern pattern).cornerIncidences) ∨
  (∃ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
      b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j+1)) ∧
      accept b.cornerIncidences cycle.cornerIncidences)

private abbrev IsHalfSixIntervalRepairPattern {n p : ℕ} (paths : Fin p → List (Fin n))
    (cells : Finset (Fin p × Fin n)) : Prop :=
  IsHalfSixIntervalRepairSupport paths (fun a b => cells = a ∪ b)

private def IsMixedRectangleRepairPattern {n p : ℕ} (paths : Fin p → List (Fin n))
    (cells : Finset (Fin p × Fin n)) : Prop :=
  ∃ (i j k : Fin p) (x y z : Fin n),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∈ paths i ∧ x ∈ paths j ∧ x ∈ paths k ∧
      y ∈ paths i ∧ y ∈ paths j ∧ z ∈ paths i ∧ z ∈ paths k ∧
      cells = commonVertexPairRectangle i j x y ∪ commonVertexPairRectangle i k x z

private def IsJointRepairPattern {n p : ℕ} (paths : Fin p → List (Fin n))
    (cells : Finset (Fin p × Fin n)) : Prop :=
  IsMixedRectangleRepairPattern paths cells ∨ IsHalfSixIntervalRepairPattern paths cells

/-- The distinct sets of occupied incidences witnessing mixed rectangles,
backward terminals, or return interval overlaps. -/
noncomputable def jointRepairPatterns {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact (pieceIncidences paths univ).powerset.filter (IsJointRepairPattern paths)

private theorem mem_jointRepairPatterns {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} :
    cells ∈ jointRepairPatterns paths ↔ IsJointRepairPattern paths cells := by
  classical
  change cells ∈ (pieceIncidences paths univ).powerset.filter _ ↔ _
  rw [mem_filter, mem_powerset]
  refine ⟨And.right, fun pattern => ⟨?_, pattern⟩⟩
  rcases pattern with ⟨i, j, k, x, y, z, ij, ik, _, xy, xz, _, xi, xj, xk, yi, yj, zi, zk, rfl⟩ |
    ⟨v, pattern, _, rfl⟩ | ⟨b, cycle, j, _, rfl⟩
  · exact union_subset
      (commonVertexPairRectangles_support _ _ (commonVertexPairRectangle_mem ij xy xi yi xj yj))
      (commonVertexPairRectangles_support _ _ (commonVertexPairRectangle_mem ik xz xi zi xk zk))
  · exact union_subset (bridge_corner_support _) (cycle_corner_support _)
  · exact union_subset (bridge_corner_support _) (cycle_corner_support _)

private theorem jointRepairPatterns_card_lower {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (member : cells ∈ jointRepairPatterns paths) : 6 ≤ cells.card := by
  rcases mem_jointRepairPatterns.mp member with
    ⟨i, j, k, x, y, z, ij, ik, jk, xy, xz, yz, _, _, _, _, _, _, _, rfl⟩ |
    ⟨v, pattern, _, rfl⟩ | ⟨b, cycle, j, _, rfl⟩
  · rw [mixed_rectangle_union_card ij ik jk xy xz yz]
    decide
  · simpa only [bridge_corner_card] using card_le_card (subset_union_left :
      pattern.triangle.cornerIncidences ⊆ pattern.triangle.cornerIncidences ∪ _)
  · simpa only [bridge_corner_card] using card_le_card (subset_union_left :
      b.cornerIncidences ⊆ b.cornerIncidences ∪ cycle.cornerIncidences)

private theorem bridge_cycle_hit_iff {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths)
    (deleted : Finset (Fin p × Fin n)) :
    (((b.cornerIncidences ∪ cycle.cornerIncidences) ∩ deleted).Nonempty) ↔
      ¬(b.AvoidsDeletedIncidences deleted ∧ cycle.AvoidsDeletedIncidences deleted) := by
  rw [bridge_avoids_iff_disjoint, cycle_avoids_iff_disjoint, ← disjoint_union_left,
    Finset.not_disjoint_iff_nonempty_inter]

/-- The finite family gives exactly the two incidence cover tests. -/
theorem hits_jointRepairPatterns_iff {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p × Fin n)) :
    (∀ cells ∈ jointRepairPatterns paths, (cells ∩ deleted).Nonempty) ↔
      HitsMixedRectangleUnions paths deleted ∧ HalfSixIntervalTriangleIncidenceCover paths deleted := by
  constructor
  · intro hits
    refine ⟨?_, ?_, ?_⟩
    · intro i j k x y z ij ik jk xy xz yz xi xj xk yi yj zi zk
      exact hits _ (mem_jointRepairPatterns.mpr
        (Or.inl ⟨i, j, k, x, y, z, ij, ik, jk, xy, xz, yz, xi, xj, xk, yi, yj, zi, zk, rfl⟩))
    · intro v pattern backward
      exact (bridge_cycle_hit_iff ..).mp
        (hits _ (mem_jointRepairPatterns.mpr (Or.inr (Or.inl ⟨v, pattern, backward, rfl⟩))))
    · intro b cycle j overlaps
      exact (bridge_cycle_hit_iff ..).mp
        (hits _ (mem_jointRepairPatterns.mpr (Or.inr (Or.inr ⟨b, cycle, j, overlaps, rfl⟩))))
  · rintro ⟨mixed, interval⟩ cells member
    rcases mem_jointRepairPatterns.mp member with
      ⟨i, j, k, x, y, z, ij, ik, jk, xy, xz, yz, xi, xj, xk, yi, yj, zi, zk, rfl⟩ |
      ⟨v, pattern, backward, rfl⟩ | ⟨b, cycle, j, overlaps, rfl⟩
    · exact mixed ij ik jk xy xz yz xi xj xk yi yj zi zk
    · exact (bridge_cycle_hit_iff ..).mpr (interval.1 v pattern backward)
    · exact (bridge_cycle_hit_iff ..).mpr (interval.2 b cycle j overlaps)

/-- A common mask meets the two tests and pays at most `(5E+M)/11`,
where `E` counts distinct patterns and `M` counts occupied incidences. -/
theorem exists_jointRepairPattern_cover {n p : ℕ} (paths : Fin p → List (Fin n)) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      HitsMixedRectangleUnions paths deleted ∧ HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      11 * deleted.card ≤ 5 * (jointRepairPatterns paths).card + (pieceIncidences paths univ).card := by
  classical
  obtain ⟨chosen, supported, hits, count⟩ :=
    finite_hitting_set_card 5 (pieceIncidences paths univ) (jointRepairPatterns paths)
      (fun edge member => mem_powerset.mp (mem_filter.mp member).1)
      (fun _ member => jointRepairPatterns_card_lower member)
  obtain ⟨mixed, interval⟩ := (hits_jointRepairPatterns_iff paths chosen).mp hits
  exact ⟨chosen, supported, mixed, interval, count⟩

/-- If ten times the number of patterns is at most nine times the incidence
mass, the two tests have a common mask retaining at least half the mass. -/
theorem exists_jointRepairPattern_cover_half_mass {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup)
    (sparse : 10 * (jointRepairPatterns paths).card ≤ 9 * (∑ i, (paths i).length)) :
    ∃ deleted, HitsMixedRectangleUnions paths deleted ∧ HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      (∑ i, (paths i).length) ≤
        2 * ((∑ i, (paths i).length) - (pieceIncidences paths univ ∩ deleted).card) := by
  obtain ⟨deleted, supported, mixed, safe, count⟩ := exists_jointRepairPattern_cover paths
  refine ⟨deleted, mixed, safe, ?_⟩
  rw [pieceIncidences_card simple univ] at count
  rw [inter_eq_right.mpr supported]
  omega

/-- Sparse joint repair patterns give an indexed half-six cleaner at the
output averages with a factor of 1568. -/
theorem regularization_list_output_average_half_six_of_sparse_joint_patterns
    {n p : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sparse : 10 * (jointRepairPatterns paths).card ≤ 9 * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1568 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨deleted, mixed, interval, charge⟩ :=
    exists_jointRepairPattern_cover_half_mass paths simple sparse
  exact regularization_list_output_average_half_six_of_mixed_rectangle_and_triangle_cover
    paths simple deleted mixed interval charge free hn hp dense long

/-- The same pattern count gives a distinct nonempty half-six cleaner at
the output averages with a factor of 28224. -/
theorem regularization_literal_output_average_half_six_of_sparse_joint_patterns
    {n p : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (sparse : 10 * (jointRepairPatterns paths).card ≤ 9 * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 28224 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨deleted, mixed, interval, charge⟩ :=
    exists_jointRepairPattern_cover_half_mass paths (fun i => (valid i).2) sparse
  exact regularization_literal_output_average_half_six_of_mixed_rectangle_and_triangle_cover
    paths distinct valid deleted mixed interval charge free hn hp dense

/-- The union of two rectangles sharing one incidence is counted once by
its occupied cells, independently of how the rectangles were listed. -/
theorem mixedRectangleUnion_mem_jointRepairPatterns {n p : ℕ}
    {paths : Fin p → List (Fin n)} {i j k : Fin p} {x y z : Fin n}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xi : x ∈ paths i) (xj : x ∈ paths j) (xk : x ∈ paths k)
    (yi : y ∈ paths i) (yj : y ∈ paths j) (zi : z ∈ paths i) (zk : z ∈ paths k) :
    commonVertexPairRectangle i j x y ∪ commonVertexPairRectangle i k x z ∈ jointRepairPatterns paths :=
  mem_jointRepairPatterns.mpr
    (Or.inl ⟨i, j, k, x, y, z, ij, ik, jk, xy, xz, yz, xi, xj, xk, yi, yj, zi, zk, rfl⟩)


/-- The distinct incidence sets witnessing backward terminal and return
interval obstructions. Repeated-intersection rectangles are separate. -/
noncomputable def halfSixIntervalRepairPatterns {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact (jointRepairPatterns paths).filter (IsHalfSixIntervalRepairPattern paths)

private theorem mem_halfSixIntervalRepairPatterns {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} :
    cells ∈ halfSixIntervalRepairPatterns paths ↔ IsHalfSixIntervalRepairPattern paths cells := by
  classical
  exact ⟨fun on => (mem_filter.mp on).2, fun on =>
    mem_filter.mpr ⟨mem_jointRepairPatterns.mpr (Or.inr on), on⟩⟩

/-- Each interval pattern is supported on the original occupied cells. -/
theorem halfSixIntervalRepairPatterns_supported {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ halfSixIntervalRepairPatterns paths) :
    cells ⊆ pieceIncidences paths univ := by
  classical
  have joint : cells ∈ jointRepairPatterns paths := (mem_filter.mp on).1
  exact mem_powerset.mp (mem_filter.mp joint).1

/-- An interval pattern contains between six and twelve occupied cells. -/
theorem halfSixIntervalRepairPatterns_card_bounds {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ halfSixIntervalRepairPatterns paths) :
    6 ≤ cells.card ∧ cells.card ≤ 12 := by
  classical
  have joint : cells ∈ jointRepairPatterns paths := (mem_filter.mp on).1
  refine ⟨jointRepairPatterns_card_lower joint, ?_⟩
  rcases mem_halfSixIntervalRepairPatterns.mp on with
    ⟨v, pattern, _, rfl⟩ | ⟨b, cycle, j, _, rfl⟩
  · exact (card_union_le _ _).trans (by simp only [bridge_corner_card, cycle_corner_card, Nat.reduceAdd]; exact le_rfl)
  · exact (card_union_le _ _).trans (by simp only [bridge_corner_card, cycle_corner_card, Nat.reduceAdd]; exact le_rfl)

/-- Hitting interval patterns is exactly the input interval cover test. -/
theorem hits_halfSixIntervalRepairPatterns_iff {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p × Fin n)) :
    (∀ cells ∈ halfSixIntervalRepairPatterns paths, (cells ∩ deleted).Nonempty) ↔
      HalfSixIntervalTriangleIncidenceCover paths deleted := by
  constructor
  · intro hits
    constructor
    · intro v pattern backward
      exact (bridge_cycle_hit_iff ..).mp (hits _
        (mem_halfSixIntervalRepairPatterns.mpr (Or.inl ⟨v, pattern, backward, rfl⟩)))
    · intro b cycle j overlaps
      exact (bridge_cycle_hit_iff ..).mp (hits _
        (mem_halfSixIntervalRepairPatterns.mpr (Or.inr ⟨b, cycle, j, overlaps, rfl⟩)))
  · intro cover cells member
    rcases mem_halfSixIntervalRepairPatterns.mp member with
      ⟨v, pattern, backward, rfl⟩ | ⟨b, cycle, j, overlaps, rfl⟩
    · exact (bridge_cycle_hit_iff ..).mpr (cover.1 v pattern backward)
    · exact (bridge_cycle_hit_iff ..).mpr (cover.2 b cycle j overlaps)

/-- A pair records the two incidence supports separately when they
witness a backward terminal or a return-interval overlap. -/
noncomputable def halfSixIntervalRepairPairs {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n) × Finset (Fin p × Fin n)) := by
  classical
  let support := (pieceIncidences paths univ).powerset
  exact (support ×ˢ support).filter
    (fun pair => IsHalfSixIntervalRepairSupport paths (fun a b => pair = (a,b)))

private theorem mem_halfSixIntervalRepairPairs {n p : ℕ} {paths : Fin p → List (Fin n)}
    {pair : Finset (Fin p × Fin n) × Finset (Fin p × Fin n)} :
    pair ∈ halfSixIntervalRepairPairs paths ↔
      IsHalfSixIntervalRepairSupport paths (fun a b => pair = (a,b)) := by
  classical
  let support := (pieceIncidences paths univ).powerset
  change pair ∈ (support.product support).filter _ ↔ _
  rw [mem_filter]
  refine ⟨And.right, fun hits => ⟨mem_product.mpr ?_,hits⟩⟩
  rcases hits with ⟨v, pattern, _, rfl⟩ | ⟨b, cycle, _, _, rfl⟩
  · exact ⟨mem_powerset.mpr (bridge_corner_support _), mem_powerset.mpr (cycle_corner_support _)⟩
  · exact ⟨mem_powerset.mpr (bridge_corner_support _), mem_powerset.mpr (cycle_corner_support _)⟩

/-- Both sides of an obstruction pair are nonempty occupied supports. -/
theorem halfSixIntervalRepairPairs_supported {n p : ℕ} {paths : Fin p → List (Fin n)}
    {pair : Finset (Fin p × Fin n) × Finset (Fin p × Fin n)}
    (on : pair ∈ halfSixIntervalRepairPairs paths) :
    pair.1.Nonempty ∧ pair.2.Nonempty ∧
      pair.1 ⊆ pieceIncidences paths univ ∧ pair.2 ⊆ pieceIncidences paths univ := by
  have nonempty (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) :
      b.cornerIncidences.Nonempty ∧ cycle.cornerIncidences.Nonempty ∧
        b.cornerIncidences ⊆ pieceIncidences paths univ ∧ cycle.cornerIncidences ⊆ pieceIncidences paths univ := by
    refine ⟨card_pos.mp (by simp [bridge_corner_card]), ?_, bridge_corner_support _, cycle_corner_support _⟩
    exact ⟨(cycle.row 0, cycle.vertex 0), mem_biUnion.mpr ⟨0, mem_univ _, by simp⟩⟩
  rcases mem_halfSixIntervalRepairPairs.mp on with ⟨v, pattern, _, rfl⟩ | ⟨b, cycle, _, _, rfl⟩
  · exact nonempty pattern.triangle (DirectedRowTriangle.ofTerminalPattern pattern)
  · exact nonempty b cycle

/-- Each side of an interval obstruction pair has six occupied cells. -/
theorem halfSixIntervalRepairPairs_card_eq_six {n p : ℕ} {paths : Fin p → List (Fin n)}
    {pair : Finset (Fin p × Fin n) × Finset (Fin p × Fin n)}
    (on : pair ∈ halfSixIntervalRepairPairs paths) :
    pair.1.card = 6 ∧ pair.2.card = 6 := by
  rcases mem_halfSixIntervalRepairPairs.mp on with ⟨v, pattern, _, rfl⟩ | ⟨b, cycle, _, _, rfl⟩
  · exact ⟨bridge_corner_card _, cycle_corner_card _⟩
  · exact ⟨bridge_corner_card _, cycle_corner_card _⟩

/-- Taking the union in each pair recovers exactly the interval obstruction
sets, with coincident unions counted once. -/
theorem halfSixIntervalRepairPatterns_eq_pair_unions {n p : ℕ} (paths : Fin p → List (Fin n)) :
    halfSixIntervalRepairPatterns paths =
      (halfSixIntervalRepairPairs paths).image (fun pair => pair.1 ∪ pair.2) := by
  classical
  ext cells
  rw [mem_image, mem_halfSixIntervalRepairPatterns]
  constructor
  · intro pattern
    rcases pattern with ⟨v, obstruction, earlier, rfl⟩ | ⟨b, cycle, j, overlaps, rfl⟩
    · exact ⟨_, mem_halfSixIntervalRepairPairs.mpr (Or.inl ⟨v, obstruction, earlier, rfl⟩), rfl⟩
    · exact ⟨_, mem_halfSixIntervalRepairPairs.mpr (Or.inr ⟨b, cycle, j, overlaps, rfl⟩), rfl⟩
  · rintro ⟨pair, on, rfl⟩
    rcases mem_halfSixIntervalRepairPairs.mp on with ⟨v, obstruction, earlier, rfl⟩ |
      ⟨b, cycle, j, overlaps, rfl⟩
    · exact Or.inl ⟨v, obstruction, earlier, rfl⟩
    · exact Or.inr ⟨b, cycle, j, overlaps, rfl⟩

private theorem bridge_corners_two_rows {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) {a : Fin p × Fin n} (on : a ∈ b.cornerIncidences) :
    ∃ j : Fin p, j ≠ a.1 ∧ a.2 ∈ paths j := by
  rcases mem_insert.mp on with rfl | on
  · exact ⟨b.arc 0,(b.river_ne_arc 0).symm,(b.arcStep 0).1⟩
  rcases mem_insert.mp on with rfl | on
  · exact ⟨b.arc 1,(b.river_ne_arc 1).symm,(b.arcStep 1).2.1⟩
  obtain ⟨i,_,here⟩ := mem_biUnion.mp on
  fin_cases i
  · rcases mem_insert.mp here with rfl | here
    · exact ⟨b.river,b.river_ne_arc 0,b.riverStep.1⟩
    obtain rfl := mem_singleton.mp here
    exact ⟨b.arc 1,fun h => (by decide : (1 : Fin 2) ≠ 0) (b.distinctArcs h),(b.arcStep 1).1⟩
  · rcases mem_insert.mp here with rfl | here
    · exact ⟨b.arc 0,fun h => (by decide : (0 : Fin 2) ≠ 1) (b.distinctArcs h),(b.arcStep 0).2.1⟩
    obtain rfl := mem_singleton.mp here
    exact ⟨b.river,b.river_ne_arc 1,b.riverStep.2.1⟩

private theorem cycle_corners_two_rows {n p : ℕ} {paths : Fin p → List (Fin n)}
    (cycle : DirectedRowTriangle paths) {a : Fin p × Fin n} (on : a ∈ cycle.cornerIncidences) :
    ∃ j : Fin p, j ≠ a.1 ∧ a.2 ∈ paths j := by
  obtain ⟨i,_,here⟩ := mem_biUnion.mp on
  rcases mem_insert.mp here with rfl | here
  · have diff : i + 2 ≠ i := by fin_cases i <;> decide
    have previous : i + 2 + 1 = i := by fin_cases i <;> decide
    have endpoint : cycle.vertex i ∈ paths (cycle.row (i + 2)) := by
      simpa only [previous] using (cycle.step (i + 2)).2.1
    exact ⟨cycle.row (i + 2),fun eq => diff (cycle.distinctRows eq),endpoint⟩
  obtain rfl := mem_singleton.mp here
  have diff : i + 1 ≠ i := by fin_cases i <;> decide
  exact ⟨cycle.row (i + 1),fun eq => diff (cycle.distinctRows eq),(cycle.step (i + 1)).1⟩

/-- Each occupied corner of an interval obstruction uses a vertex that
occurs on at least one other row. -/
theorem halfSixIntervalRepairPatterns_corner_has_second_row {n p : ℕ}
    {paths : Fin p → List (Fin n)} {cells : Finset (Fin p × Fin n)}
    (on : cells ∈ halfSixIntervalRepairPatterns paths) {a : Fin p × Fin n} (inCells : a ∈ cells) :
    ∃ j : Fin p, j ≠ a.1 ∧ a.2 ∈ paths j := by
  rcases mem_halfSixIntervalRepairPatterns.mp on with
    ⟨v, pattern, _, rfl⟩ | ⟨b, cycle, j, _, rfl⟩
  · exact (mem_union.mp inCells).elim
      (bridge_corners_two_rows pattern.triangle)
      (cycle_corners_two_rows (DirectedRowTriangle.ofTerminalPattern pattern))
  · exact (mem_union.mp inCells).elim (bridge_corners_two_rows b) (cycle_corners_two_rows cycle)

private theorem river_corner_mem {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) :
    (b.river,b.vertex 0) ∈ b.cornerIncidences ∧
      (b.river,b.vertex 2) ∈ b.cornerIncidences := by
  exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..)⟩

private theorem arc_corners_mem {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) (i : Fin 2) :
    (b.arc i,b.vertex i.castSucc) ∈ b.cornerIncidences ∧
      (b.arc i,b.vertex i.succ) ∈ b.cornerIncidences := by
  constructor
  · exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩))
  · exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩))

private theorem cycle_corners_mem {n p : ℕ} {paths : Fin p → List (Fin n)}
    (c : DirectedRowTriangle paths) (i : Fin 3) :
    (c.row i,c.vertex i) ∈ c.cornerIncidences ∧
      (c.row i,c.vertex (i+1)) ∈ c.cornerIncidences :=
  ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩,
    mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩⟩

private def intervalBridgeWithSteps {n p : ℕ} {src dst : Fin p → List (Fin n)}
    (b : Bridge (Before src) 1)
    (send : ∀ ⦃i u v⦄, (i,u) ∈ b.cornerIncidences → (i,v) ∈ b.cornerIncidences →
      Before src i u v → Before dst i u v) : Bridge (Before dst) 1 where
  vertex := b.vertex
  arc := b.arc
  river := b.river
  distinctVertices := b.distinctVertices
  distinctArcs := b.distinctArcs
  river_ne_arc := b.river_ne_arc
  riverStep := send (river_corner_mem b).1 (river_corner_mem b).2 b.riverStep
  arcStep i := send (arc_corners_mem b i).1 (arc_corners_mem b i).2 (b.arcStep i)

private def intervalCycleWithSteps {n p : ℕ} {src dst : Fin p → List (Fin n)}
    (c : DirectedRowTriangle src)
    (send : ∀ ⦃i u v⦄, (i,u) ∈ c.cornerIncidences → (i,v) ∈ c.cornerIncidences →
      Before src i u v → Before dst i u v) : DirectedRowTriangle dst where
  row := c.row
  distinctRows := c.distinctRows
  vertex := c.vertex
  step i := send (cycle_corners_mem c i).1 (cycle_corners_mem c i).2 (c.step i)

private theorem support_pair_of_preserved_steps {n p : ℕ} {src dst : Fin p → List (Fin n)}
    {pair : Finset (Fin p × Fin n) × Finset (Fin p × Fin n)}
    (on : pair ∈ halfSixIntervalRepairPairs src)
    (send : ∀ ⦃i u v⦄, (i,u) ∈ pair.1 ∪ pair.2 → (i,v) ∈ pair.1 ∪ pair.2 →
      Before src i u v → Before dst i u v) : pair ∈ halfSixIntervalRepairPairs dst := by
  apply mem_halfSixIntervalRepairPairs.mpr
  rcases mem_halfSixIntervalRepairPairs.mp on with
    ⟨v,pattern,backward,rfl⟩ | ⟨b,c,j,overlap,rfl⟩
  · let b := intervalBridgeWithSteps pattern.triangle
      (fun {_ _ _} left right step => send (mem_union_left _ left) (mem_union_left _ right) step)
    let c := intervalCycleWithSteps (DirectedRowTriangle.ofTerminalPattern pattern)
      (fun {_ _ _} left right step => send (mem_union_right _ left) (mem_union_right _ right) step)
    let moved : HalfSixTerminalPattern dst v :=
      { triangle := b, terminal := pattern.terminal, cycle := pattern.cycle
        distinctCycleRows := pattern.distinctCycleRows, river_ne_cycle := pattern.river_ne_cycle
        arc_ne_cycle := pattern.arc_ne_cycle, firstCorner := pattern.firstCorner
        secondCorner := pattern.secondCorner, outStep := c.step 0, middleStep := c.step 1
        inStep := c.step 2, earlier := pattern.earlier }
    exact Or.inl ⟨v,moved,backward,rfl⟩
  · let newBridge := intervalBridgeWithSteps b
      (fun {_ _ _} left right step => send (mem_union_left _ left) (mem_union_left _ right) step)
    let newCycle := intervalCycleWithSteps c
      (fun {_ _ _} left right step => send (mem_union_right _ left) (mem_union_right _ right) step)
    have cycleLeft := mem_union_right b.cornerIncidences (cycle_corners_mem c j).1
    have cycleRight := mem_union_right b.cornerIncidences (cycle_corners_mem c j).2
    have sameOverlap : newBridge.UsesReturnInterval (newCycle.row j) (newCycle.vertex j) (newCycle.vertex (j+1)) := by
      rcases overlap with ⟨i,owned,enter,exit⟩ | ⟨owned,enter,inside,exit⟩
      · have arcLeft := mem_union_left c.cornerIncidences (arc_corners_mem b i).1
        have arcRight := mem_union_left c.cornerIncidences (arc_corners_mem b i).2
        exact Or.inl ⟨i,owned,send cycleLeft (owned ▸ arcLeft) enter,
          send (owned ▸ arcRight) cycleRight exit⟩
      · have start := mem_union_left c.cornerIncidences (river_corner_mem b).1
        have finish := mem_union_left c.cornerIncidences (river_corner_mem b).2
        exact Or.inr ⟨owned,send (owned ▸ start) cycleLeft enter,
          send cycleLeft (owned ▸ finish) inside, send (owned ▸ finish) cycleRight exit⟩
    exact Or.inr ⟨newBridge,newCycle,j,sameOverlap,rfl⟩

/-- Keeping ordered sublists preserves exactly the interval support pairs
whose two sets of occupied corners remain present. -/
theorem mem_halfSixIntervalRepairPairs_sublist_iff {n p : ℕ}
    {paths cut : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (cut i).Sublist (paths i))
    {pair : Finset (Fin p × Fin n) × Finset (Fin p × Fin n)} :
    pair ∈ halfSixIntervalRepairPairs cut ↔ pair ∈ halfSixIntervalRepairPairs paths ∧
      pair.1 ∪ pair.2 ⊆ pieceIncidences cut univ := by
  constructor
  · intro on
    have within := halfSixIntervalRepairPairs_supported on
    exact ⟨support_pair_of_preserved_steps on (fun {i _ _} _ _ step => listBefore_of_sublist (simple i) (sub i) step),
      union_subset within.2.2.1 within.2.2.2⟩
  · rintro ⟨on,within⟩
    exact support_pair_of_preserved_steps on (fun {i _ _} left right step =>
      (listBefore_sublist_iff (simple i) (sub i)
        (mem_pieceIncidences.mp (within left)).2 (mem_pieceIncidences.mp (within right)).2).mpr step)

/-- In an incidence erasure a support pair survives exactly when none
of its occupied corners is deleted. -/
theorem halfSixIntervalRepairPairs_erase {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (deleted : Finset (Fin p × Fin n)) :
    halfSixIntervalRepairPairs (erasePieceIncidences paths deleted) =
      (halfSixIntervalRepairPairs paths).filter (fun pair => Disjoint (pair.1 ∪ pair.2) deleted) := by
  classical
  ext pair
  rw [mem_filter, mem_halfSixIntervalRepairPairs_sublist_iff simple (erasePieceIncidences_sublist paths deleted)]
  apply and_congr_right
  intro on
  have within := halfSixIntervalRepairPairs_supported on
  constructor
  · intro keep
    exact Finset.disjoint_left.mpr (fun x here => (mem_erasePieceIncidences.mp (mem_pieceIncidences.mp (keep here)).2).2)
  · intro apart x here
    have original := (mem_union.mp here).elim (fun h => within.2.2.1 h) (fun h => within.2.2.2 h)
    exact mem_pieceIncidences.mpr ⟨mem_univ _,mem_erasePieceIncidences.mpr
      ⟨(mem_pieceIncidences.mp original).2,Finset.disjoint_left.mp apart here⟩⟩

/-- The exact survivor rule also holds for distinct obstruction unions. -/
theorem halfSixIntervalRepairPatterns_erase {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (deleted : Finset (Fin p × Fin n)) :
    halfSixIntervalRepairPatterns (erasePieceIncidences paths deleted) =
      (halfSixIntervalRepairPatterns paths).filter (fun cells => Disjoint cells deleted) := by
  classical
  ext cells
  rw [mem_filter, halfSixIntervalRepairPatterns_eq_pair_unions, halfSixIntervalRepairPairs_erase paths simple,
    halfSixIntervalRepairPatterns_eq_pair_unions, mem_image, mem_image]
  constructor
  · rintro ⟨pair,on,rfl⟩
    exact ⟨⟨pair,(mem_filter.mp on).1,rfl⟩,(mem_filter.mp on).2⟩
  · rintro ⟨⟨pair,on,rfl⟩,apart⟩
    exact ⟨pair,mem_filter.mpr ⟨on,apart⟩,rfl⟩

/-- Erasing cells outside all interval obstructions leaves the
support pairs unchanged. -/
theorem halfSixIntervalRepairPairs_erase_outside_patterns {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (deleted : Finset (Fin p × Fin n))
    (outside : ∀ cells ∈ halfSixIntervalRepairPatterns paths, Disjoint cells deleted) :
    halfSixIntervalRepairPairs (erasePieceIncidences paths deleted) = halfSixIntervalRepairPairs paths := by
  classical
  rw [halfSixIntervalRepairPairs_erase paths simple]
  apply filter_eq_self.mpr
  intro pair on
  apply outside
  rw [halfSixIntervalRepairPatterns_eq_pair_unions]
  exact mem_image_of_mem _ on

/-- Cells at vertices occurring in only one row can be erased
without changing the interval support pairs. -/
theorem halfSixIntervalRepairPairs_erase_single_occurrences {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (deleted : Finset (Fin p × Fin n))
    (single : ∀ a ∈ deleted, ∀ j, j ≠ a.1 → a.2 ∉ paths j) :
    halfSixIntervalRepairPairs (erasePieceIncidences paths deleted) = halfSixIntervalRepairPairs paths := by
  apply halfSixIntervalRepairPairs_erase_outside_patterns paths simple
  intro cells on
  apply Finset.disjoint_left.mpr
  intro cell here killed
  obtain ⟨j,ne,there⟩ := halfSixIntervalRepairPatterns_corner_has_second_row on here
  exact single cell killed j ne there

private theorem bridge_corner_neighbor_on_row {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) {a : Fin p × Fin n} (on : a ∈ b.cornerIncidences) :
    ∃ v, v ≠ a.2 ∧ (a.1,v) ∈ b.cornerIncidences := by
  have ne : b.vertex 0 ≠ b.vertex 2 := fun eq => (by decide : (0 : Fin 3) ≠ 2) (b.distinctVertices eq)
  rcases mem_insert.mp on with rfl | rest
  · exact ⟨b.vertex 2,ne.symm,(river_corner_mem b).2⟩
  rcases mem_insert.mp rest with rfl | arcs
  · exact ⟨b.vertex 0,ne,(river_corner_mem b).1⟩
  obtain ⟨i,_,here⟩ := mem_biUnion.mp arcs
  have neArc := listBefore_ne (b.arcStep i)
  rcases mem_insert.mp here with rfl | last
  · exact ⟨b.vertex i.succ,neArc.symm,(arc_corners_mem b i).2⟩
  obtain rfl := mem_singleton.mp last
  exact ⟨b.vertex i.castSucc,neArc,(arc_corners_mem b i).1⟩

private theorem bridge_corner_neighbor_on_vertex {n p : ℕ} {paths : Fin p → List (Fin n)}
    (b : Bridge (Before paths) 1) {a : Fin p × Fin n} (on : a ∈ b.cornerIncidences) :
    ∃ j, j ≠ a.1 ∧ (j,a.2) ∈ b.cornerIncidences := by
  rcases mem_insert.mp on with rfl | rest
  · exact ⟨b.arc 0,(b.river_ne_arc 0).symm,(arc_corners_mem b 0).1⟩
  rcases mem_insert.mp rest with rfl | arcs
  · exact ⟨b.arc 1,(b.river_ne_arc 1).symm,(arc_corners_mem b 1).2⟩
  obtain ⟨i,_,here⟩ := mem_biUnion.mp arcs
  fin_cases i
  · rcases mem_insert.mp here with rfl | last
    · exact ⟨b.river,b.river_ne_arc 0,(river_corner_mem b).1⟩
    obtain rfl := mem_singleton.mp last
    exact ⟨b.arc 1,fun h => (by decide : (1 : Fin 2) ≠ 0) (b.distinctArcs h),(arc_corners_mem b 1).1⟩
  · rcases mem_insert.mp here with rfl | last
    · exact ⟨b.arc 0,fun h => (by decide : (0 : Fin 2) ≠ 1) (b.distinctArcs h),(arc_corners_mem b 0).2⟩
    obtain rfl := mem_singleton.mp last
    exact ⟨b.river,b.river_ne_arc 1,(river_corner_mem b).2⟩

private theorem cycle_corner_neighbor_on_row {n p : ℕ} {paths : Fin p → List (Fin n)}
    (c : DirectedRowTriangle paths) {a : Fin p × Fin n} (on : a ∈ c.cornerIncidences) :
    ∃ v, v ≠ a.2 ∧ (a.1,v) ∈ c.cornerIncidences := by
  obtain ⟨i,_,here⟩ := mem_biUnion.mp on
  have ne := listBefore_ne (c.step i)
  rcases mem_insert.mp here with rfl | last
  · exact ⟨c.vertex (i+1),ne.symm,(cycle_corners_mem c i).2⟩
  obtain rfl := mem_singleton.mp last
  exact ⟨c.vertex i,ne,(cycle_corners_mem c i).1⟩

private theorem cycle_corner_neighbor_on_vertex {n p : ℕ} {paths : Fin p → List (Fin n)}
    (c : DirectedRowTriangle paths) {a : Fin p × Fin n} (on : a ∈ c.cornerIncidences) :
    ∃ j, j ≠ a.1 ∧ (j,a.2) ∈ c.cornerIncidences := by
  obtain ⟨i,_,here⟩ := mem_biUnion.mp on
  rcases mem_insert.mp here with rfl | last
  · have diff : i+2 ≠ i := by fin_cases i <;> decide
    have previous : i+2+1 = i := by fin_cases i <;> decide
    refine ⟨c.row (i+2),fun eq => diff (c.distinctRows eq),?_⟩
    simpa only [previous] using (cycle_corners_mem c (i+2)).2
  obtain rfl := mem_singleton.mp last
  have diff : i+1 ≠ i := by fin_cases i <;> decide
  exact ⟨c.row (i+1),fun eq => diff (c.distinctRows eq),(cycle_corners_mem c (i+1)).1⟩

/-- Every corner of an interval obstruction has a second corner on
its row and a second corner at its vertex, inside the same pattern. -/
theorem halfSixIntervalRepairPatterns_corner_neighbors {n p : ℕ}
    {paths : Fin p → List (Fin n)} {cells : Finset (Fin p × Fin n)}
    (on : cells ∈ halfSixIntervalRepairPatterns paths) {a : Fin p × Fin n} (inCells : a ∈ cells) :
    (∃ v, v ≠ a.2 ∧ (a.1,v) ∈ cells) ∧ (∃ j, j ≠ a.1 ∧ (j,a.2) ∈ cells) := by
  have pair {b : Bridge (Before paths) 1} {c : DirectedRowTriangle paths}
      (here : a ∈ b.cornerIncidences ∪ c.cornerIncidences) :
      (∃ v, v ≠ a.2 ∧ (a.1,v) ∈ b.cornerIncidences ∪ c.cornerIncidences) ∧
        (∃ j, j ≠ a.1 ∧ (j,a.2) ∈ b.cornerIncidences ∪ c.cornerIncidences) := by
    rcases mem_union.mp here with onB | onC
    · obtain ⟨v,neV,memV⟩ := bridge_corner_neighbor_on_row b onB
      obtain ⟨j,neJ,memJ⟩ := bridge_corner_neighbor_on_vertex b onB
      exact ⟨⟨v,neV,mem_union_left _ memV⟩,⟨j,neJ,mem_union_left _ memJ⟩⟩
    · obtain ⟨v,neV,memV⟩ := cycle_corner_neighbor_on_row c onC
      obtain ⟨j,neJ,memJ⟩ := cycle_corner_neighbor_on_vertex c onC
      exact ⟨⟨v,neV,mem_union_right _ memV⟩,⟨j,neJ,mem_union_right _ memJ⟩⟩
  rcases mem_halfSixIntervalRepairPatterns.mp on with ⟨v,p,_,rfl⟩ | ⟨b,c,j,_,rfl⟩
  · exact pair (b := p.triangle) (c := DirectedRowTriangle.ofTerminalPattern p) inCells
  · exact pair (b := b) (c := c) inCells

/-- The distinct seven-cell mixed rectangle unions, counted without the
triangle interval patterns. -/
noncomputable def mixedRectangleRepairPatterns {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact (pieceIncidences paths univ).powerset.filter (IsMixedRectangleRepairPattern paths)

theorem mixedRectangleRepairPatterns_supported {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ mixedRectangleRepairPatterns paths) :
    cells ⊆ pieceIncidences paths univ := by
  classical
  exact mem_powerset.mp (mem_filter.mp on).1

private theorem mem_mixedRectangleRepairPatterns {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} :
    cells ∈ mixedRectangleRepairPatterns paths ↔ IsMixedRectangleRepairPattern paths cells := by
  classical
  rw [mixedRectangleRepairPatterns,mem_filter,mem_powerset]
  refine ⟨And.right, fun pattern => ⟨?_,pattern⟩⟩
  exact mem_powerset.mp (mem_filter.mp (mem_jointRepairPatterns.mpr (Or.inl pattern))).1

theorem mixedRectangleRepairPatterns_card {n p : ℕ} {paths : Fin p → List (Fin n)}
    {cells : Finset (Fin p × Fin n)} (on : cells ∈ mixedRectangleRepairPatterns paths) :
    cells.card = 7 := by
  obtain ⟨i,j,k,x,y,z,ij,ik,jk,xy,xz,yz,_,_,_,_,_,_,_,rfl⟩ :=
    mem_mixedRectangleRepairPatterns.mp on
  exact mixed_rectangle_union_card ij ik jk xy xz yz

/-- Hitting the finite family of distinct mixed rectangle unions is
equivalent to the incidence-mask condition. -/
theorem hits_mixedRectangleRepairPatterns_iff {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p × Fin n)) :
    (∀ cells ∈ mixedRectangleRepairPatterns paths, (cells ∩ deleted).Nonempty) ↔
      HitsMixedRectangleUnions paths deleted := by
  constructor
  · intro hits i j k x y z ij ik jk xy xz yz xi xj xk yi yj zi zk
    exact hits _ (mem_mixedRectangleRepairPatterns.mpr
      ⟨i,j,k,x,y,z,ij,ik,jk,xy,xz,yz,xi,xj,xk,yi,yj,zi,zk,rfl⟩)
  · intro hits cells on
    obtain ⟨i,j,k,x,y,z,ij,ik,jk,xy,xz,yz,xi,xj,xk,yi,yj,zi,zk,rfl⟩ :=
      mem_mixedRectangleRepairPatterns.mp on
    exact hits ij ik jk xy xz yz xi xj xk yi yj zi zk

end OnlineReachabilityPreservers
