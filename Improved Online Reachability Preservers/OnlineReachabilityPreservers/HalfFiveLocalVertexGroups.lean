import Mathlib.Combinatorics.Pigeonhole
import OnlineReachabilityPreservers.HalfFiveProjection
import OnlineReachabilityPreservers.WidthBlockProfiles

/-! Fit vertex copies when opposite partners can vary from one vertex
to another. The final half-five cleaning theorem accepts fitted rows
of mass at least five sixths of the original mass. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- A group occupies a vertex when any one of its rows does. -/
noncomputable def widthLocalGroupMarks {I V : Type*} [Fintype I] [Fintype V]
    (paths : I → List V) (group : V → I → I) (g : I) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ i, group v i=g ∧ v∈paths i)

theorem mem_widthLocalGroupMarks {I V : Type*} [Fintype I] [Fintype V]
    {paths : I → List V} {group : V → I → I} {g : I} {v : V} :
    v∈widthLocalGroupMarks paths group g ↔ ∃ i, group v i=g ∧ v∈paths i := by
  classical
  simp [widthLocalGroupMarks]

abbrev LocalGroupedWidthVertex {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : V → I → I) (R : ℕ) :=
  VertexBlockIndex (widthLocalGroupMarks paths group) R

/-- Split the incident groups into consecutive blocks, then assign the
same copy to every row of a group at the vertex. -/
noncomputable def widthLocallyGroupedRows {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : V → I → I) (R : ℕ) (i : I) :
    List (LocalGroupedWidthVertex paths group R) :=
  (paths i).attach.map fun v => vertexCopy (widthLocalGroupMarks paths group) R (group v.val i)
    ⟨v.val,mem_widthLocalGroupMarks.mpr ⟨i,rfl,v.property⟩⟩

@[simp] theorem widthLocallyGroupedRows_project {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : V → I → I) (R : ℕ) (i : I) :
    (widthLocallyGroupedRows paths group R i).map Sigma.fst=paths i := by
  let project (v : LocalGroupedWidthVertex paths group R) := v.fst
  let copy (v : {v // v∈paths i}) : LocalGroupedWidthVertex paths group R :=
    vertexCopy (widthLocalGroupMarks paths group) R (group v.val i)
      ⟨v.val,mem_widthLocalGroupMarks.mpr ⟨i,rfl,v.property⟩⟩
  change ((paths i).attach.map copy).map project=paths i
  exact List.map_map.trans (List.attach_map_subtype_val _)

/-- A projected two-step return retains its end label whenever opposite
rows share a group at the return vertex. The groups need no monotonicity in arrival order. -/
theorem widthLocallyGroupedRows_halfFive {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (group : V → I → I) (R : ℕ)
    (together : ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x → group x i=group x j) :
    HalfBridgeFree (Before (widthLocallyGroupedRows paths group R)) 5 := by
  let copies := widthLocallyGroupedRows paths group R
  let project (v : LocalGroupedWidthVertex paths group R) := v.fst
  have step {i x y} (given : Before copies i x y) : Before paths i (project x) (project y) := by
    have safe := listBefore_map project ((widthLocallyGroupedRows_project paths group R i).symm ▸ simple i) given
    change SourceAudit.BeforeIn
      (fun j => (widthLocallyGroupedRows paths group R j).map Sigma.fst) i (project x) (project y) at safe
    have projected : (fun j => (widthLocallyGroupedRows paths group R j).map Sigma.fst)=paths :=
      funext (widthLocallyGroupedRows_project paths group R)
    rwa [projected] at safe
  refine free.split_list_vertices_five_of_no_split_return project (fun {_ _ _} => step) ?_
  intro i j x y z a b same
  have sameGroup := together (step a) (same ▸ step b)
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp a.1
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp b.2.1
  change u.val=v.val at same
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  change u=v at same
  subst v
  change group u i = group u j at sameGroup
  unfold vertexCopy
  simp only [sameGroup]
  rfl

/-- The groups incident to a copied vertex are exactly the image of
its incident rows under the group map. -/
theorem widthLocallyGroupedRows_occurrences_image {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : V → I → I) (R : ℕ) (v : LocalGroupedWidthVertex paths group R) :
    (occurrences (fun i => (widthLocallyGroupedRows paths group R i).toFinset) v).image (group v.fst) =
      occurrences (splitVertices (widthLocalGroupMarks paths group) R) v := by
  classical
  let marks := widthLocalGroupMarks paths group
  let copies := widthLocallyGroupedRows paths group R
  ext g
  simp only [mem_image,mem_occurrences,List.mem_toFinset]
  constructor
  · rintro ⟨i,on,rfl⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp on
    exact mem_map.mpr ⟨⟨x.val,mem_widthLocalGroupMarks.mpr ⟨i,rfl,x.property⟩⟩,mem_attach _ _,rfl⟩
  · intro on
    obtain ⟨x,_,rfl⟩ := mem_map.mp on
    rcases x with ⟨u, marked⟩
    obtain ⟨i, eq, present⟩ := mem_widthLocalGroupMarks.mp marked
    subst g
    exact ⟨i, List.mem_map.mpr ⟨⟨u, present⟩, List.mem_attach _ _, rfl⟩, rfl⟩

/-- If each group contains at most two rows, a full group block is
incident to at least R and at most 2R rows. -/
theorem widthLocallyGroupedRows_block_profile {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : V → I → I) {R : ℕ} (positive : 0<R)
    (small : ∀ v g, ((univ : Finset I).filter (fun i => group v i=g)).card≤2) :
    let sets := fun i => (widthLocallyGroupedRows paths group R i).toFinset
    (∀ v, (occurrences sets v).card≤2*R) ∧
    ∃ full : Finset (LocalGroupedWidthVertex paths group R),
      (∀ v∈full, R≤(occurrences sets v).card) ∧ (univ \ full).card=Fintype.card V := by
  classical
  let marks := widthLocalGroupMarks paths group
  let sets := fun i => (widthLocallyGroupedRows paths group R i).toFinset
  have image (v : LocalGroupedWidthVertex paths group R) :
      (occurrences sets v).image (group v.fst)=occurrences (splitVertices marks R) v :=
    widthLocallyGroupedRows_occurrences_image paths group R v
  constructor
  · intro v
    have fiberBound : (occurrences sets v).card ≤ 2*((occurrences sets v).image (group v.fst)).card := by
      by_contra! excess
      obtain ⟨g,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (fun i on => mem_image_of_mem (group v.fst) on) (by simpa only [Nat.mul_comm] using excess)
      have smallFiber : ((occurrences sets v).filter (fun i => group v.fst i=g)).card≤2 :=
        (card_le_card (by
          intro i on
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp on).2⟩)).trans (small v.fst g)
      omega
    rw [image] at fiberBound
    exact fiberBound.trans (Nat.mul_le_mul_left _ (splitVertices_degree marks positive v))
  · refine ⟨nonfinalWidthBlocks (occurrences marks) R,?_,nonfinalWidthBlocks_remainders _ _⟩
    intro v on
    have degree : (occurrences (splitVertices marks R) v).card=R := by
      rw [splitVertices_occurrences]
      exact orderBlock_card_of_full _ positive (mem_filter.mp on).2
    calc
      R = (occurrences (splitVertices marks R) v).card := degree.symm
      _ = ((occurrences sets v).image (group v.fst)).card := congrArg Finset.card (image v).symm
      _ ≤ _ := card_image_le

/-- Floor the factor-four cap and halve it. At most two unit
rounding losses occur per original row or vertex. -/
theorem originalHalfWidth_capacity {M q : ℕ} (positive : 0 < q) :
    4 * M < 2 * (((4 * M / q) / 2) * q) + 2 * q := by
  let L := 4 * M / q
  let R := L / 2
  have floor := four_average_width_product positive (M := M)
  change 4 * M < L * q + q at floor
  have block : L ≤ 2 * R + 1 := by
    have div := Nat.mod_add_div L 2
    have bound : L % 2 < 2 := Nat.mod_lt _ (by decide)
    change L % 2 + 2 * R = L at div
    omega
  have paid : L * q ≤ 2 * (R * q) + q := calc
    _ ≤ (2 * R + 1) * q := Nat.mul_le_mul_right _ block
    _ = _ := by ring
  change 4 * M < 2 * (R * q) + 2 * q
  omega

/-- After fitting path widths and grouping opposite comparisons at
each vertex, use the quadratic vertex-trim charge to pay for peeling. -/
theorem regularization_list_frozen_half_five_of_locally_grouped_rows_and_charge {I : Type*}
    [LinearOrder I] [Fintype I] {n p M retention : ℕ} (pieces : I → List (Fin n))
    (pieceSimple : ∀ i, (pieces i).Nodup) (piecesFree : HalfBridgeFree (Before pieces) 5)
    (group : Fin n → I → I)
    (together : ∀ ⦃i j x y⦄, Before pieces i x y → Before pieces j y x → group x i = group x j)
    (small : ∀ v g, ((univ : Finset I).filter (fun i => group v i = g)).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (pathsFit : Fintype.card I ≤ p) (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (positive : 0 < retention) (total : ∑ i, (pieces i).length ≤ M)
    (charge : let K := ∑ i, (pieces i).length
      ∀ loss : ℕ, 4 * ((4 * M / n / 2) * n) * loss ≤ K ^ 2 →
        (M:ℝ) / retention ≤ (K:ℝ) - loss - (M:ℝ) / 2) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let D := 4 * M / n
  let R := D / 2
  let copies := widthLocallyGroupedRows pieces group R
  let sets := fun i => (copies i).toFinset
  let K := ∑ i : I, (copies i).length
  have copiesFree : HalfBridgeFree (Before copies) 5 :=
    widthLocallyGroupedRows_halfFive pieces pieceSimple piecesFree group R
      (fun {_ _ _ _} x y => together x y)
  have copySimple (i : I) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((widthLocallyGroupedRows_project pieces group R i).symm ▸ pieceSimple i)
  have sameLength (i : I) : (copies i).length=(pieces i).length := by
    let project (v : LocalGroupedWidthVertex pieces group R) := v.fst
    calc
      (copies i).length = ((copies i).map project).length := (List.length_map (f := project)).symm
      _ = (pieces i).length := congrArg List.length (widthLocallyGroupedRows_project pieces group R i)
  have cardMass : (∑ i : I, (sets i).card)=K :=
    sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (copySimple i))
  have Kcount : K = ∑ i, (pieces i).length :=
    sum_congr rfl (fun i _ => sameLength i)
  have limit : K ≤ M := Kcount ▸ total
  have room : M ≤ R * n := by
    have capacity := originalHalfWidth_capacity (M := M) hn
    change 4 * M < 2 * (R * n) + 2 * n at capacity
    omega
  have Mpos : 0<M := hn.trans_le dense
  have Rpos : 0<R := by
    by_contra! absent
    rw [Nat.eq_zero_of_le_zero absent,zero_mul] at room
    omega
  obtain ⟨degree,full,profile,remainder⟩ := widthLocallyGroupedRows_block_profile pieces group Rpos small
  have rest : (univ \ full).card≤n := by simpa only [Fintype.card_fin] using remainder.le
  have fits : (∑ i : I, (sets i).card)≤R*n := cardMass ▸ limit.trans room
  obtain ⟨A,verticesFit,loss,quad,conserved⟩ :=
    trim_full_vertex_blocks_quadratic_of_lower_bound sets full Rpos profile rest fits
  rw [rectanglePaths_univ_rows_mass,cardMass] at conserved
  change 4*(R*n)*loss≤(∑ i : I, (sets i).card)^2 at quad
  rw [cardMass] at quad
  have length (i : I) : (copies i).length ≤ 4 * M / p := by
    rw [sameLength]
    exact width i
  have degreeCap (v : LocalGroupedWidthVertex pieces group R) : (occurrences sets v).card≤D :=
    (degree v).trans (Nat.mul_div_le D 2)
  refine regularization_list_frozen_after_kept_vertices (half := true) (k := 5)
    copies copySimple copiesFree hn hp dense long positive A verticesFit
    pathsFit length degreeCap limit ?_
  change (M:ℝ)/retention ≤ ((∑ v ∈ A, (occurrences sets v).card : ℕ):ℝ)
    -(M:ℝ)/(4*(n:ℝ))*A.card-(M:ℝ)/(4*(p:ℝ))*(Fintype.card I:ℝ)
  have vFee : (M:ℝ)/(4*(n:ℝ))*A.card ≤ (M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(n:ℝ))*(n:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr verticesFit) (by positivity)
    _ = _ := by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']
  have pFee : (M:ℝ)/(4*(p:ℝ))*(Fintype.card I) ≤ (M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(p:ℝ))*(p:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pathsFit) (by positivity)
    _ = _ := by field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne']
  have paid := charge loss (Kcount ▸ quad)
  rw [← Kcount] at paid
  have sumEq : ((∑ v ∈ A, (occurrences sets v).card : ℕ):ℝ)+(loss:ℝ)=(K:ℝ) := by
    exact_mod_cast conserved
  linarith only [vFee, pFee, paid, sumEq]


/-- A fitted path family with opposite comparisons confined to groups
of size at most two can be split at vertices and peeled within the original
budgets. The path widths and mass are measured against the original input. -/
theorem regularization_list_frozen_half_five_of_locally_grouped_rows {I : Type*}
    [LinearOrder I] [Fintype I] {n p M : ℕ} (pieces : I → List (Fin n))
    (pieceSimple : ∀ i, (pieces i).Nodup) (piecesFree : HalfBridgeFree (Before pieces) 5)
    (group : Fin n → I → I)
    (together : ∀ ⦃i j x y⦄, Before pieces i x y → Before pieces j y x → group x i = group x j)
    (small : ∀ v g, ((univ : Finset I).filter (fun i => group v i = g)).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (pathsFit : Fintype.card I ≤ p) (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (enough : 5 * M ≤ 6 * ∑ i, (pieces i).length) (total : ∑ i, (pieces i).length ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_locally_grouped_rows_and_charge pieces pieceSimple
    piecesFree group (fun {_ _ _ _} a b => together a b) small hn hp dense long pathsFit width (by decide) total
  let K := ∑ i, (pieces i).length
  let R := (4 * M / n) / 2
  have Mpos : 0 < M := hn.trans_le dense
  have Kpos : 0 < K := by
    change 5 * M ≤ 6 * K at enough
    omega
  have room : M ≤ R * n := by
    have capacity := originalHalfWidth_capacity (M := M) hn
    change 4 * M < 2 * (R * n) + 2 * n at capacity
    omega
  dsimp only
  intro loss quad
  have lossBound : 4 * loss ≤ K := by
    apply (Nat.mul_le_mul_left_iff Kpos).mp
    calc
      K * (4 * loss) ≤ (R * n) * (4 * loss) := Nat.mul_le_mul_right _ (total.trans room)
      _ = 4 * (R * n) * loss := by ring
      _ ≤ K ^ 2 := quad
      _ = K * K := by ring
  have big : 5 * (M:ℝ) ≤ 6 * (K:ℝ) := by exact_mod_cast enough
  have few : 4 * (loss:ℝ) ≤ (K:ℝ) := by exact_mod_cast lossBound
  change (M:ℝ) / 8 ≤ (K:ℝ) - loss - (M:ℝ) / 2
  linarith only [big, few]

/-- Two rows make opposite comparisons that both involve this vertex. -/
def OppositeAtVertex {I V : Type*} [DecidableEq V]
    (rows : I → List V) (x : V) (i j : I) : Prop :=
  ∃ y, (Before rows i x y ∧ Before rows j y x) ∨
    (Before rows j x y ∧ Before rows i y x)

theorem OppositeAtVertex.symm {I V : Type*} [DecidableEq V] {rows : I → List V}
    {x : V} {i j : I} (h : OppositeAtVertex rows x i j) : OppositeAtVertex rows x j i := by
  obtain ⟨y, pair⟩ := h
  exact ⟨y, pair.symm⟩

/-- Each row has at most one opposite partner at a given vertex.
The same row can have different partners at other vertices. -/
def UniqueOppositePartnersAtVertices {I V : Type*} [DecidableEq V] (rows : I → List V) : Prop :=
  ∀ ⦃x i j k⦄, OppositeAtVertex rows x i j → OppositeAtVertex rows x i k → j = k

private theorem exists_pair_groups {I V : Type*} [LinearOrder I] [Fintype I]
    (rel : V → I → I → Prop)
    (symm : ∀ x ⦃i j⦄, rel x i j → rel x j i)
    (unique : ∀ ⦃x i j k⦄, rel x i j → rel x i k → j = k) :
    ∃ group : V → I → I, (∀ ⦃x i j⦄, rel x i j → group x i = group x j) ∧
      (∀ x g, ((univ : Finset I).filter (fun i => group x i = g)).card ≤ 2) := by
  classical
  let mate (x : V) (i : I) := if found : ∃ j, rel x i j then found.choose else i
  have mate_eq {x i j} (opposite : rel x i j) : mate x i = j := by
    have found : ∃ j', rel x i j' := ⟨j, opposite⟩
    simp only [mate, dite_eq_left found]
    exact unique found.choose_spec opposite
  have twice (x : V) (i : I) : mate x (mate x i) = i := by
    by_cases found : ∃ j, rel x i j
    · obtain ⟨j, opposite⟩ := found
      rw [mate_eq opposite, mate_eq (symm x opposite)]
    · have same : mate x i = i := by simp only [mate, dite_eq_right found]
      rw [same, same]
  let group (x : V) (i : I) := min i (mate x i)
  refine ⟨group, ?_, ?_⟩
  · intro x i j opposite
    simp only [group, mate_eq opposite, mate_eq (symm x opposite), min_comm]
  · intro x g
    have sub : ((univ : Finset I).filter (fun i => group x i = g)) ⊆ {g, mate x g} := by
      intro i on
      have tie := (mem_filter.mp on).2
      change min i (mate x i) = g at tie
      rcases min_cases i (mate x i) with first | second
      · exact mem_insert.mpr (Or.inl (first.1.symm.trans tie))
      · have same : mate x i = g := second.1.symm.trans tie
        have same' : i = mate x g := (twice x i).symm.trans (congrArg (mate x) same)
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr same'))
    exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))

/-- Finish original-average half-five cleaning from already fitted
path pieces. Opposite pairs need only form a matching at each vertex. -/
theorem regularization_list_frozen_half_five_of_fitted_local_partners_and_charge {I : Type*}
    [LinearOrder I] [Fintype I] {n p M retention : ℕ} (pieces : I → List (Fin n))
    (simple : ∀ i, (pieces i).Nodup) (free : HalfBridgeFree (Before pieces) 5)
    (unique : UniqueOppositePartnersAtVertices pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (pathsFit : Fintype.card I ≤ p) (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (positive : 0 < retention) (total : ∑ i, (pieces i).length ≤ M)
    (charge : let K := ∑ i, (pieces i).length
      ∀ loss : ℕ, 4 * ((4 * M / n / 2) * n) * loss ≤ K ^ 2 →
        (M:ℝ) / retention ≤ (K:ℝ) - loss - (M:ℝ) / 2) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨group, together, small⟩ := exists_pair_groups (OppositeAtVertex pieces)
    (fun _ {_ _} h => h.symm) (fun {_ _ _ _} a b => unique a b)
  exact regularization_list_frozen_half_five_of_locally_grouped_rows_and_charge pieces simple free group
    (fun {_ _ _ _} a b => together ⟨_, Or.inl ⟨a,b⟩⟩) small hn hp dense long pathsFit width positive total charge

/-- Finish original-average half-five cleaning from already fitted
path pieces. Opposite pairs need only form a matching at each vertex. -/
theorem regularization_list_frozen_half_five_of_fitted_local_opposite_partners {I : Type*}
    [LinearOrder I] [Fintype I] {n p M : ℕ} (pieces : I → List (Fin n))
    (simple : ∀ i, (pieces i).Nodup) (free : HalfBridgeFree (Before pieces) 5)
    (unique : UniqueOppositePartnersAtVertices pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (pathsFit : Fintype.card I ≤ p) (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (enough : 5 * M ≤ 6 * ∑ i, (pieces i).length) (total : ∑ i, (pieces i).length ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨group, together, small⟩ := exists_pair_groups (OppositeAtVertex pieces)
    (fun _ {_ _} h => h.symm) (fun {_ _ _ _} a b => unique a b)
  exact regularization_list_frozen_half_five_of_locally_grouped_rows pieces simple free group
    (fun {_ _ _ _} a b => together ⟨_, Or.inl ⟨a,b⟩⟩) small hn hp dense long pathsFit width enough total

end OnlineReachabilityPreservers
