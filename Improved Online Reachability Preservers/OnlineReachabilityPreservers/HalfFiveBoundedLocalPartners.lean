import OnlineReachabilityPreservers.ShortReturnPiecePacking
import OnlineReachabilityPreservers.HalfFiveLocalVertexGroups
import OnlineReachabilityPreservers.HalfFivePathRepair
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Original-average half-five cleaning when opposite partners can vary
by vertex and each pair's common vertices fit one original-width piece.
The path blocks keep each cohort together, and the vertex copies keep
each local pair together. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- Both sides of an opposite comparison put its endpoints together,
or both sides separate them. -/
def AlignedOppositePieces {I J V : Type*} [DecidableEq V] (rows : I → List V)
    (pieces : J → List V) (parent : J → I) : Prop :=
  ∀ ⦃i j x y⦄, Before rows i x y → Before rows j y x →
    ((∃ a, parent a = i ∧ x ∈ pieces a ∧ y ∈ pieces a) ↔
      (∃ b, parent b = j ∧ x ∈ pieces b ∧ y ∈ pieces b))

/-- Coordinated membership of the two ends of every opposite comparison
rules out both orientations of a crossing at the path cuts. -/
theorem halfFive_of_alignedOppositePieces {p : ℕ} {J V : Type*} [LinearOrder J] [LinearOrder V]
    {rows : Fin p → List V} {pieces : J → List V} {parent : J → Fin p}
    (free : HalfBridgeFree (Before rows) 5) (simple : ∀ i, (pieces i).Nodup)
    (mono : Monotone parent) (steps : ∀ ⦃i x y⦄, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (aligned : AlignedOppositePieces rows pieces parent) :
    HalfBridgeFree (Before pieces) 5 := by
  classical
  have samePiece {i j x} (same : parent i = parent j) (left : x ∈ pieces i) (right : x ∈ pieces j) :
      i = j := by
    by_contra different
    exact apart different same left right
  have noConflict {a b} (edge : OppositeWidthConflict rows pieces parent a b) : False := by
    rcases edge with ⟨same, _, x, ⟨i, diff, sameParent, on, corner, forward, backward⟩ |
      ⟨j, diff, sameParent, on, corner, forward, backward⟩⟩
    · have opposite := aligned forward (same.symm ▸ steps backward)
      obtain ⟨c, cp, onC, cornerC⟩ := opposite.mpr ⟨b.1, rfl, backward.2.1, same.symm ▸ backward.1⟩
      exact diff ((samePiece (sameParent.trans cp.symm) on onC).trans (samePiece cp cornerC corner))
    · have opposite := aligned (steps forward) (same.symm ▸ backward)
      obtain ⟨c, cp, onC, cornerC⟩ := opposite.mp ⟨a.1, rfl, forward.1, forward.2.1⟩
      exact diff ((samePiece (sameParent.trans cp.symm) on onC).trans
        (samePiece cp (same ▸ cornerC) corner))
  have kept := eraseOppositeWidthConflicts_halfFree free simple mono (fun {_ _ _} step => steps step)
    (fun {_ _ _} different same left right => apart different same left right) ∅ (fun {_ _} edge => (noConflict edge).elim)
  have equal : erasePieceIncidences pieces ∅ = pieces := by
    funext i
    simp [erasePieceIncidences]
  rwa [equal] at kept

/-- Disjoint cuts cannot increase the number of opposite partners
at a particular vertex, even when a parent has many pieces. -/
theorem uniqueOppositePartnersAtVertices_of_disjoint_pieces {I J V : Type*} [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {parent : J → I}
    (unique : UniqueOppositePartnersAtVertices rows)
    (steps : ∀ ⦃i x y⦄, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    UniqueOppositePartnersAtVertices pieces := by
  have lift {x i j} (pair : OppositeAtVertex pieces x i j) :
      OppositeAtVertex rows x (parent i) (parent j) := by
    obtain ⟨y, h | h⟩ := pair
    · exact ⟨y, Or.inl ⟨steps h.1, steps h.2⟩⟩
    · exact ⟨y, Or.inr ⟨steps h.1, steps h.2⟩⟩
  have member {x i j} (pair : OppositeAtVertex pieces x i j) : x ∈ pieces j := by
    obtain ⟨_, h | h⟩ := pair
    · exact h.2.2.1
    · exact h.1.1
  intro x i j k a b
  by_contra different
  exact apart different (unique (lift a) (lift b)) (member a) (member b)


/-- Trim a path family with a half-width profile to the original row
budget, then group local opposite partners before splitting vertices. -/
theorem regularization_list_frozen_half_five_of_piece_profile {n p M : ℕ}
    {J : Type*} [Fintype J] [LinearOrder J] (pieces : J → List (Fin n))
    (freePieces : HalfBridgeFree (Before pieces) 5) (uniquePieces : UniqueOppositePartnersAtVertices pieces)
    (simple : ∀ i, (pieces i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : 2 * p ≤ M) :
    let L := 4 * M / p
    (∑ i, (pieces i).length) = M →
    (∀ i, (pieces i).length ≤ L) →
    (∃ full : Finset J, (∀ i ∈ full, L / 2 ≤ (pieces i).length) ∧ (univ \ full).card ≤ p) →
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let L := 4 * M / p
  let R := L / 2
  dsimp only
  intro mass width profile
  obtain ⟨full, degree, remainder⟩ := profile
  have Mpos : 0 < M := hn.trans_le dense
  have capacity : 3 * M ≤ 2 * (R * p) := by
    have floor := four_average_width_product hp (M := M)
    change 4 * M < L * p + p at floor
    have block : L ≤ 2 * R + 1 := by
      have div := Nat.mod_add_div L 2
      have bound : L % 2 < 2 := Nat.mod_lt _ (by decide)
      change L % 2 + 2 * R = L at div
      omega
    have paid : L * p ≤ 2 * (R * p) + p := calc
      _ ≤ (2 * R + 1) * p := Nat.mul_le_mul_right _ block
      _ = _ := by ring
    change 2 * p ≤ M at long
    omega
  have Rpos : 0 < R := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no, zero_mul] at capacity
    omega
  have fits : (∑ i, (pieces i).length) ≤ R * p := by
    rw [mass]
    omega
  obtain ⟨B, budget, loss⟩ :=
    trim_full_weight_blocks_quadratic_of_lower_bound (fun i => (pieces i).length)
      full Rpos degree remainder fits
  let omitted := ∑ i ∈ univ \ B, (pieces i).length
  change 4 * (R * p) * omitted ≤ (∑ i, (pieces i).length)^2 at loss
  rw [mass] at loss
  have omission : 6 * omitted ≤ M := by
    apply (Nat.mul_le_mul_left_iff Mpos).mp
    calc
      M * (6 * omitted) = (2 * (3 * M)) * omitted := by ring
      _ ≤ (2 * (2 * (R * p))) * omitted :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ capacity)
      _ = 4 * (R * p) * omitted := by ring
      _ ≤ M ^ 2 := loss
      _ = M * M := by ring
  have massFit : omitted + (∑ i ∈ B, (pieces i).length) = M :=
    (sum_sdiff (subset_univ B)).trans mass
  let selected (i : B) := pieces i.val
  have selectedFree : HalfBridgeFree (Before selected) 5 := by
    intro d cutoff bridge earlier
    exact freePieces cutoff (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))
      earlier
  have selectedUnique : UniqueOppositePartnersAtVertices selected := by
    intro x i j k a b
    exact Subtype.ext (uniquePieces (x := x) (i := i.val) (j := j.val) (k := k.val) a b)
  have selectedMass : (∑ i : B, (selected i).length) = ∑ i ∈ B, (pieces i).length :=
    sum_attach B (fun i => (pieces i).length)
  refine regularization_list_frozen_half_five_of_fitted_local_opposite_partners selected
    (fun i => simple i.val) selectedFree selectedUnique hn hp dense (by omega)
    ((Fintype.card_coe B).le.trans budget) (fun i => width i.val) ?_ ?_
  · rw [selectedMass]
    omega
  · rw [selectedMass]
    omega

/-- Once aligned path cuts have a half-width block profile, the ordinary
trim and local vertex grouping finish the cleaning at the original caps.
No common rank or common block numbering is required of opposite partners. -/
theorem regularization_list_frozen_half_five_of_aligned_piece_profile {n p : ℕ}
    {J : Type*} [Fintype J] [LinearOrder J] (rows : Fin p → List (Fin n)) (pieces : J → List (Fin n))
    (parent : J → Fin p) (mono : Monotone parent)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ ⦃i x y⦄, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (aligned : AlignedOppositePieces rows pieces parent)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : 2 * p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    let L := 4 * M / p
    (∑ i, (pieces i).length) = M →
    (∀ i, (pieces i).length ≤ L) →
    (∃ full : Finset J, (∀ i ∈ full, L / 2 ≤ (pieces i).length) ∧ (univ \ full).card ≤ p) →
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_piece_profile pieces
    (halfFive_of_alignedOppositePieces free simple mono (fun {_ _ _} s => steps s)
      (fun {_ _ _} a b c d => apart a b c d) aligned)
    (uniqueOppositePartnersAtVertices_of_disjoint_pieces unique (fun {_ _ _} s => steps s)
      (fun {_ _ _} a b c d => apart a b c d))
    simple hn hp dense long

theorem CappedPathPartition.of_labels {V A : Type*} [DecidableEq V] [DecidableEq A]
    (vertices : Finset V) (linked : V → V → Prop) (label : V → A) (width : ℕ)
    (cap : ∀ a, (vertices.filter (fun x => label x = a)).card ≤ width)
    (safe : ∀ ⦃x y⦄, linked x y → x ∈ vertices ∧ y ∈ vertices ∧ label x = label y) :
    ∃ groups, CappedPathPartition vertices linked width groups := by
  classical
  let fiber (a : A) := vertices.filter (fun x => label x = a)
  let groups := (vertices.image label).image fiber
  refine ⟨groups, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro on
      obtain ⟨part, among, inside⟩ := mem_biUnion.mp on
      obtain ⟨a,_,rfl⟩ := mem_image.mp among
      exact (mem_filter.mp inside).1
    · intro on
      exact mem_biUnion.mpr ⟨fiber (label x), mem_image_of_mem fiber (mem_image_of_mem label on),
        mem_filter.mpr ⟨on, rfl⟩⟩
  · intro a onA b onB distinct
    obtain ⟨u,_,rfl⟩ := mem_image.mp onA
    obtain ⟨v,_,rfl⟩ := mem_image.mp onB
    refine disjoint_left.mpr (fun x left right => distinct ?_)
    have same := (mem_filter.mp left).2.symm.trans (mem_filter.mp right).2
    exact congrArg fiber same
  · intro part on
    obtain ⟨a, occupied, rfl⟩ := mem_image.mp on
    obtain ⟨x, present, same⟩ := mem_image.mp occupied
    exact ⟨x, mem_filter.mpr ⟨present, same⟩⟩
  · intro part on
    obtain ⟨a,_,rfl⟩ := mem_image.mp on
    exact cap a
  · intro x y step
    obtain ⟨onX, onY, same⟩ := safe step
    exact ⟨fiber (label x), mem_image_of_mem fiber (mem_image_of_mem label onX),
      mem_filter.mpr ⟨onX, rfl⟩, mem_filter.mpr ⟨onY, same.symm⟩⟩

noncomputable def localOppositeCohort {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x : V) : I ⊕ V := by
  classical
  exact if partner : ∃ j, OppositeAtVertex rows x i j then Sum.inl partner.choose else Sum.inr x

theorem localOppositeCohort_partner {I V : Type*} [DecidableEq V] {rows : I → List V}
    (unique : UniqueOppositePartnersAtVertices rows) {i j : I} {x : V}
    (opposite : OppositeAtVertex rows x i j) : localOppositeCohort rows i x = Sum.inl j := by
  classical
  have partner : ∃ j', OppositeAtVertex rows x i j' := ⟨j, opposite⟩
  simp only [localOppositeCohort, dite_eq_left partner, Sum.inl.injEq]
  exact unique partner.choose_spec opposite

theorem oppositeAtVertex_of_cohort {I V : Type*} [DecidableEq V] {rows : I → List V}
    {i j : I} {x : V} (eq : localOppositeCohort rows i x = Sum.inl j) :
    OppositeAtVertex rows x i j := by
  classical
  by_cases found : ∃ j', OppositeAtVertex rows x i j'
  · simp only [localOppositeCohort, dite_eq_left found, Sum.inl.injEq] at eq
    exact eq ▸ found.choose_spec
  · simp [localOppositeCohort, found] at eq

private theorem cohort_is_private {I V : Type*} [DecidableEq V] {rows : I → List V}
    {i : I} {x y : V} (eq : localOppositeCohort rows i x = Sum.inr y) :
    x = y := by
  classical
  by_cases found : ∃ j, OppositeAtVertex rows x i j
  · simp [localOppositeCohort, found] at eq
  · simpa only [localOppositeCohort, dite_eq_right found, Sum.inr.injEq] using eq

private theorem OppositeAtVertex.mem_right {I V : Type*} [DecidableEq V]
    {rows : I → List V} {i j : I} {x : V} (pair : OppositeAtVertex rows x i j) : x ∈ rows j := by
  obtain ⟨y,h | h⟩ := pair
  · exact h.2.2.1
  · exact h.1.1

/-- An opposite cohort at a vertex may use a different partner from
another cohort in the same row. Each nontrivial cohort fits the width
when the corresponding pair's common vertices fit. -/
theorem exists_capped_path_partition_of_local_opposite_partners {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (unique : UniqueOppositePartnersAtVertices rows)
    (width : 0 < L)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ L) (i : Fin p) :
    ∃ groups, CappedPathPartition (rows i).toFinset
      (fun x y => ∃ j, Before rows i x y ∧ Before rows j y x) L groups := by
  classical
  refine CappedPathPartition.of_labels _ _ (localOppositeCohort rows i) _ ?_ ?_
  · intro a
    cases a with
    | inl j =>
      let fiber := (rows i).toFinset.filter (fun x => localOppositeCohort rows i x = Sum.inl j)
      by_cases occupied : fiber.Nonempty
      · obtain ⟨x, on⟩ := occupied
        have pair := oppositeAtVertex_of_cohort (mem_filter.mp on).2
        have inside : fiber ⊆ (rows i).toFinset ∩ (rows j).toFinset := by
          intro y onY
          obtain ⟨before, cohort⟩ := mem_filter.mp onY
          exact mem_inter.mpr ⟨before, List.mem_toFinset.mpr (oppositeAtVertex_of_cohort cohort).mem_right⟩
        exact (card_le_card inside).trans (bounded pair)
      · change fiber.card ≤ L
        rw [not_nonempty_iff_eq_empty.mp occupied, card_empty]
        exact Nat.zero_le _
    | inr x =>
      have inside : (rows i).toFinset.filter (fun y => localOppositeCohort rows i y = Sum.inr x) ⊆ {x} := by
        intro y on
        exact mem_singleton.mpr (cohort_is_private (mem_filter.mp on).2)
      exact (card_le_card inside).trans (by simpa only [card_singleton] using Nat.succ_le_of_lt width)
  · rintro x y ⟨j,forward,backward⟩
    have left := localOppositeCohort_partner unique (i := i) (j := j) (x := x)
      ⟨y, Or.inl ⟨forward, backward⟩⟩
    have right := localOppositeCohort_partner unique (i := i) (j := j) (x := y)
      ⟨x, Or.inr ⟨backward, forward⟩⟩
    exact ⟨List.mem_toFinset.mpr forward.1, List.mem_toFinset.mpr forward.2.1, left.trans right.symm⟩


/-- Original-average half-five cleaning when each incidence has at most
one opposite partner and every opposite pair's shared vertices fit one
path piece. A row can participate in several disjoint partner cohorts. -/
theorem regularization_list_frozen_half_five_of_bounded_local_partners {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ 4 * (∑ i, (rows i).length) / p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  let L := 4 * M / p
  by_cases enough : 2 * p ≤ M
  · let links (i : Fin p) (x y : Fin n) := ∃ j, Before rows i x y ∧ Before rows j y x
    have pools : ∀ i, ∃ groups, CappedPathPartition (rows i).toFinset (links i) L groups :=
      exists_capped_path_partition_of_local_opposite_partners rows unique (four_average_width hp long).1
        (fun {_ _ _} h => bounded h)
    obtain ⟨sizes, pieces, simplePieces, ⟨freePieces, uniquePieces⟩, width, mass, _, remainder⟩ :=
      split_of_capped_path_partitions_preserving simple links pools
        (fun _ pieces => HalfBridgeFree (Before pieces) 5 ∧ UniqueOppositePartnersAtVertices pieces)
        (fun sizes pieces pieceSimple _ covers steps apart together => by
          have parentMono : Monotone (fun (i : Σₗ i : Fin p, Fin (sizes i)) => i.fst) := by
            intro i j h
            rcases Sigma.Lex.le_def.mp h with hlt | ⟨eq, _⟩
            · exact hlt.le
            · exact eq.le
          have aligned : AlignedOppositePieces rows pieces Sigma.fst := by
            intro i j x y forward backward
            have onLeft : ∃ a, a.fst = i ∧ x ∈ pieces a ∧ y ∈ pieces a := by
              obtain ⟨a, ap, xa⟩ := covers forward.1
              obtain ⟨b, bp, yb⟩ := covers forward.2.1
              have same := together (ap.trans bp.symm) xa yb
                (ap.symm ▸ (show links i x y from ⟨j, forward, backward⟩))
              exact ⟨a, ap, xa, same.symm ▸ yb⟩
            have onRight : ∃ b, b.fst = j ∧ x ∈ pieces b ∧ y ∈ pieces b := by
              obtain ⟨a, ap, ya⟩ := covers backward.1
              obtain ⟨b, bp, xb⟩ := covers backward.2.1
              have same := together (ap.trans bp.symm) ya xb
                (ap.symm ▸ (show links j y x from ⟨i, backward, forward⟩))
              exact ⟨a, ap, same.symm ▸ xb, ya⟩
            exact ⟨fun _ => onRight, fun _ => onLeft⟩
          exact ⟨halfFive_of_alignedOppositePieces free pieceSimple parentMono
              (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d) aligned,
            uniqueOppositePartnersAtVertices_of_disjoint_pieces unique
              (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d)⟩)
    let full := (univ : Finset (Σₗ i : Fin p, Fin (sizes i))).filter
      (fun i => L / 2 < (pieces i).length)
    have rest : (univ \ full).card ≤ p := by
      have same : univ \ full = univ.filter (fun i => (pieces i).length ≤ L / 2) := by
        ext i
        simp [full]
      rw [same]
      exact remainder
    exact regularization_list_frozen_half_five_of_piece_profile pieces freePieces uniquePieces
      simplePieces hn hp dense enough mass width
      ⟨full, fun i on => (mem_filter.mp on).2.le, rest⟩
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long (by omega)
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ bound b _ => (allowed bound).false b,lower,upper,caps⟩


/-- The bounded local-partner construction on distinct nonempty inputs
returns a distinct nonempty witness within the same budgets and caps. -/
theorem regularization_literal_frozen_half_five_of_bounded_local_partners {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (unique : UniqueOppositePartnersAtVertices rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ 4 * (∑ i, (rows i).length) / p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_bounded_local_partners
        rows (fun i => (valid i).2) free unique hn hp dense long
        (fun {_ _ _} opposite => bounded opposite))
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

/-- Packing together the two ends of each direct opposite comparison
preserves half-bridge exclusion through five. Two-step returns need no
additional grouping at this cutoff. -/
theorem split_of_cappedShortReturnPartition_half_five_of_radius_one
    {V : Type*} [LinearOrder V] [Fintype V] {p w : ℕ} {rows : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (canGroup : HasCappedShortReturnPartition rows w 4) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List V),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      (∀ i, (pieces i).length ≤ w) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ x, (occurrences (fun i => (pieces i).toFinset) x).card =
        (occurrences (fun i => (rows i).toFinset) x).card) ∧
      ({i ∈ univ | (pieces i).length ≤ w/2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  let linked (i : Fin p) (x y : V) := Before rows i x y ∧ y ∈ reachIn (listPiecePrecedenceGraph rows) x 1
  refine split_of_capped_path_partitions_preserving simple linked canGroup
    (fun _ pieces => HalfBridgeFree (Before pieces) 5) ?_
  intro sizes pieces pieceSimple _ covers steps apart together
  let J := Σₗ i : Fin p, Fin (sizes i)
  have mono : Monotone (fun i : J => i.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  have keptTogether {i j : Fin p} {x y : V}
      (forward : Before rows i x y) (backward : Before rows j y x) :
      ∃ a : J, a.fst = i ∧ x ∈ pieces a ∧ y ∈ pieces a := by
    obtain ⟨a,atA,onA⟩ := covers forward.1
    obtain ⟨b,atB,onB⟩ := covers forward.2.1
    have backEdge : Edge (listPiecePrecedenceGraph rows) y x :=
      listPiecePrecedenceGraph_edge.mpr ⟨j,backward⟩
    have backReach : y ∈ reachIn (listPiecePrecedenceGraph rows) x 1 :=
      reachIn_succ.mpr (Or.inr ⟨x,backEdge,target_mem_reachIn _ _ _⟩)
    have same := together (atA.trans atB.symm) onA onB
      (show linked a.fst x y from atA.symm ▸ And.intro forward backReach)
    exact ⟨a,atA,onA,same.symm ▸ onB⟩
  apply halfFive_of_alignedOppositePieces free pieceSimple mono (fun {_ _ _} h => steps h)
    (fun {_ _ _} different eq left right => apart different eq left right)
  intro i j x y forward backward
  refine ⟨fun _ => ?_,fun _ => keptTogether forward backward⟩
  obtain ⟨b,atB,onY,onX⟩ := keptTogether backward forward
  exact ⟨b,atB,onX,onY⟩

end OnlineReachabilityPreservers
