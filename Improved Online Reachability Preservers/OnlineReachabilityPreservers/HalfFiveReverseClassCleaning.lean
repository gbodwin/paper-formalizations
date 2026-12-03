import Mathlib.Combinatorics.Pigeonhole
import OnlineReachabilityPreservers.HalfFiveCanonicalPathCuts
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-!
# Half-five cleaning for complete reversals

Align the width cuts of each reversed pair, then keep its surviving members
together when fitting the vertex budget. For simple half-five-free inputs
whose opposite comparisons always come from complete reversed rows, the
result meets the four original-average caps and retains at least one eighth
of the original mass.
-/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

private theorem rowLength_ge_two_of_before {I V : Type*} [DecidableEq V]
    {paths : I → List V} {i : I} {x y : V} (step : Before paths i x y) :
    2≤(paths i).length := by
  have bound := List.idxOf_lt_length_of_mem step.2.1
  have earlier := step.2.2
  omega

private theorem rows_ne_of_parallel_long {I V : Type*} [LinearOrder I] [LinearOrder V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    {i j : I} (large : 2≤(paths i).length) (same : paths i=paths j) : i=j := by
  by_contra different
  obtain ⟨x,y,tail,shape⟩ : ∃ x y tail, paths i=x::y::tail := by
    cases row : paths i with
    | nil => simp [row] at large
    | cons x rest =>
      cases rest with
      | nil => simp [row] at large
      | cons y tail => exact ⟨x,y,tail,rfl⟩
  have apart : x≠y := by
    have valid := simple i
    rw [shape,List.nodup_cons] at valid
    exact fun eq => valid.1 (by simp [eq])
  have one : Before paths i x y := by
    unfold SourceAudit.BeforeIn
    simp [shape,List.idxOf_cons_ne _ apart]
  have two : Before paths j x y := by
    unfold SourceAudit.BeforeIn at one ⊢
    rwa [← same]
  exact no_parallel_list_steps free (by decide) different one two

private theorem same_or_reverse_of_widthCanonical_eq {V : Type*} [LinearOrder V] {a b : List V}
    (same : widthCanonicalRow a=widthCanonicalRow b) : a=b ∨ a=b.reverse := by
  rcases widthCanonicalRow_eq_or_reverse a with ha | ha <;>
    rcases widthCanonicalRow_eq_or_reverse b with hb | hb
  · exact Or.inl (ha.symm.trans (same.trans hb))
  · exact Or.inr (ha.symm.trans (same.trans hb))
  · exact Or.inr (by simpa only [List.reverse_reverse] using congrArg List.reverse (ha.symm.trans (same.trans hb)))
  · exact Or.inl (by simpa only [List.reverse_reverse] using congrArg List.reverse (ha.symm.trans (same.trans hb)))

private def widthCanonicalClass {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V) (i : I) : Finset I :=
  univ.filter fun j => widthCanonicalRow (paths j)=widthCanonicalRow (paths i)

/-- Use the least parent of a nontrivial reversed class as its group
name. Short rows always have separate group names. -/
def reverseWidthGroup {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V) (i : I) : I :=
  if 2≤(paths i).length then (widthCanonicalClass paths i).min' (⟨i,by simp [widthCanonicalClass]⟩)
  else i

theorem reverseWidthGroup_canonical {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V) (i : I) :
    widthCanonicalRow (paths (reverseWidthGroup paths i))=widthCanonicalRow (paths i) := by
  unfold reverseWidthGroup
  split
  · have chosen : (widthCanonicalClass paths i).min' ⟨i,by simp [widthCanonicalClass]⟩
        ∈ widthCanonicalClass paths i := min'_mem _ _
    exact (mem_filter.mp chosen).2
  · rfl

theorem reverseWidthGroup_eq_of_opposite {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V)
    (complete : CompleteReverseComparisons paths) {i j : I} {x y : V}
    (first : Before paths i x y) (second : Before paths j y x) :
    reverseWidthGroup paths i=reverseWidthGroup paths j := by
  have same : widthCanonicalRow (paths j)=widthCanonicalRow (paths i) := by
    rw [complete first second,widthCanonicalRow_reverse]
  have firstLong := rowLength_ge_two_of_before first
  have secondLong := rowLength_ge_two_of_before second
  unfold reverseWidthGroup widthCanonicalClass
  rw [ite_eq_left firstLong,ite_eq_left secondLong]
  simp only [same]

private theorem reverseWidthGroup_parent_eq_or_opposite {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V] (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5) {i g : I}
    (member : reverseWidthGroup paths i=g) :
    i=g ∨ 2≤(paths i).length ∧ paths i=(paths g).reverse := by
  by_cases large : 2≤(paths i).length
  · have same : widthCanonicalRow (paths i)=widthCanonicalRow (paths g) := by
      rw [← member,reverseWidthGroup_canonical]
    rcases same_or_reverse_of_widthCanonical_eq same with eq | eq
    · exact Or.inl (rows_ne_of_parallel_long simple free large eq)
    · exact Or.inr ⟨large,eq⟩
  · exact Or.inl (by simpa [reverseWidthGroup,large] using member)

/-- Every representative has at most two rows. Nontrivial equal rows
are excluded by half-two-freeness, and short rows stay separate. -/
theorem reverseWidthGroup_fiber_le_two {I V : Type*} [Fintype I] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (g : I) :
    ((univ : Finset I).filter (fun i => reverseWidthGroup paths i=g)).card≤2 := by
  classical
  let fiber := (univ : Finset I).filter (fun i => reverseWidthGroup paths i=g)
  let key (i : I) := decide (i=g)
  have injective : Set.InjOn key fiber := by
    intro i ai j aj equal
    have hi := (mem_filter.mp ai).2
    have hj := (mem_filter.mp aj).2
    rcases reverseWidthGroup_parent_eq_or_opposite paths simple free hi with a | ⟨large,ai⟩
    · have b : j=g := by simpa [key,a,eq_comm] using equal
      exact a.trans b.symm
    · rcases reverseWidthGroup_parent_eq_or_opposite paths simple free hj with b | ⟨_,aj⟩
      · have old : i=g := by simpa [key,b] using equal
        exact old.trans b.symm
      · exact rows_ne_of_parallel_long simple free large (ai.trans aj.symm)
  exact (card_le_card_of_injOn key (fun _ _ => mem_univ _) injective).trans_eq (by decide : (univ : Finset Bool).card=2)

/-- A group occupies a vertex when any one of its rows does. -/
noncomputable def widthGroupMarks {I V : Type*} [Fintype I] [Fintype V]
    (paths : I → List V) (group : I → I) (g : I) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ i, group i=g ∧ v∈paths i)

theorem mem_widthGroupMarks {I V : Type*} [Fintype I] [Fintype V]
    {paths : I → List V} {group : I → I} {g : I} {v : V} :
    v∈widthGroupMarks paths group g ↔ ∃ i, group i=g ∧ v∈paths i := by
  classical
  simp [widthGroupMarks]

abbrev GroupedWidthVertex {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) :=
  VertexBlockIndex (widthGroupMarks paths group) R

/-- Split the incident groups into consecutive blocks, then assign the
same copy to every row of a group at the vertex. -/
noncomputable def widthGroupedRows {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) (i : I) :
    List (GroupedWidthVertex paths group R) :=
  (paths i).attach.map fun v => vertexCopy (widthGroupMarks paths group) R (group i)
    ⟨v.val,mem_widthGroupMarks.mpr ⟨i,rfl,v.property⟩⟩

@[simp] theorem widthGroupedRows_project {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) (i : I) :
    (widthGroupedRows paths group R i).map Sigma.fst=paths i := by
  let project (v : GroupedWidthVertex paths group R) := v.fst
  let copy (v : {v // v∈paths i}) : GroupedWidthVertex paths group R :=
    vertexCopy (widthGroupMarks paths group) R (group i)
      ⟨v.val,mem_widthGroupMarks.mpr ⟨i,rfl,v.property⟩⟩
  change ((paths i).attach.map copy).map project=paths i
  exact List.map_map.trans (List.attach_map_subtype_val _)

/-- A projected two-step return retains its end label whenever opposite
rows share a group. The groups need no monotonicity in arrival order. -/
theorem widthGroupedRows_halfFive {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (group : I → I) (R : ℕ)
    (together : ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x → group i=group j) :
    HalfBridgeFree (Before (widthGroupedRows paths group R)) 5 := by
  let copies := widthGroupedRows paths group R
  let project (v : GroupedWidthVertex paths group R) := v.fst
  have step {i x y} (given : Before copies i x y) : Before paths i (project x) (project y) := by
    have safe := listBefore_map project ((widthGroupedRows_project paths group R i).symm ▸ simple i) given
    change SourceAudit.BeforeIn
      (fun j => (widthGroupedRows paths group R j).map Sigma.fst) i (project x) (project y) at safe
    have projected : (fun j => (widthGroupedRows paths group R j).map Sigma.fst)=paths :=
      funext (widthGroupedRows_project paths group R)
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
  unfold vertexCopy
  simp only [sameGroup]
  rfl

/-- The groups incident to a copied vertex are exactly the image of
its incident rows under the group map. -/
theorem widthGroupedRows_occurrences_image {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) (R : ℕ) (v : GroupedWidthVertex paths group R) :
    (occurrences (fun i => (widthGroupedRows paths group R i).toFinset) v).image group =
      occurrences (splitVertices (widthGroupMarks paths group) R) v := by
  classical
  let marks := widthGroupMarks paths group
  let copies := widthGroupedRows paths group R
  ext g
  simp only [mem_image,mem_occurrences,List.mem_toFinset]
  constructor
  · rintro ⟨i,on,rfl⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp on
    exact mem_map.mpr ⟨⟨x.val,mem_widthGroupMarks.mpr ⟨i,rfl,x.property⟩⟩,mem_attach _ _,rfl⟩
  · intro on
    obtain ⟨x,_,rfl⟩ := mem_map.mp on
    obtain ⟨i,eq,present⟩ := mem_widthGroupMarks.mp x.property
    subst g
    exact ⟨i,List.mem_map.mpr ⟨⟨x.val,present⟩,List.mem_attach _ _,rfl⟩,rfl⟩

/-- If each group contains at most two rows, a full group block is
incident to at least R and at most 2R rows. -/
theorem widthGroupedRows_block_profile {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (group : I → I) {R : ℕ} (positive : 0<R)
    (small : ∀ g, ((univ : Finset I).filter (fun i => group i=g)).card≤2) :
    let sets := fun i => (widthGroupedRows paths group R i).toFinset
    (∀ v, (occurrences sets v).card≤2*R) ∧
    ∃ full : Finset (GroupedWidthVertex paths group R),
      (∀ v∈full, R≤(occurrences sets v).card) ∧ (univ \ full).card=Fintype.card V := by
  classical
  let marks := widthGroupMarks paths group
  let sets := fun i => (widthGroupedRows paths group R i).toFinset
  have image (v : GroupedWidthVertex paths group R) :
      (occurrences sets v).image group=occurrences (splitVertices marks R) v :=
    widthGroupedRows_occurrences_image paths group R v
  constructor
  · intro v
    have fiberBound : (occurrences sets v).card ≤ 2*((occurrences sets v).image group).card := by
      by_contra! excess
      obtain ⟨g,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (fun i on => mem_image_of_mem group on) (by simpa only [Nat.mul_comm] using excess)
      have smallFiber : ((occurrences sets v).filter (fun i => group i=g)).card≤2 :=
        (card_le_card (by
          intro i on
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp on).2⟩)).trans (small g)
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
      _ = ((occurrences sets v).image group).card := congrArg Finset.card (image v).symm
      _ ≤ _ := card_image_le

/-- Within the aligned split, opposite steps still come from complete
reverse rows, now restricted to the same block. -/
theorem canonicalPathPieces_completeReverseComparisons {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (complete : CompleteReverseComparisons paths) (L : ℕ) :
    CompleteReverseComparisons (canonicalPathPieces paths L) := by
  let pieces := canonicalPathPieces paths L
  intro i j x y forward backward
  have lift {b u v} (step : Before pieces b u v) : Before paths b.fst u v :=
    listBefore_of_sublist (paths := fun k : CanonicalPathBlockIndex paths L => paths k.fst)
      (simple b.fst) (canonicalPathPieces_sublist paths L b) step
  have reverseRow := complete (lift forward) (lift backward)
  have aligned : widthCanonicalRow (paths j.fst)=widthCanonicalRow (paths i.fst) := by
    rw [reverseRow,widthCanonicalRow_reverse]
  have onI := (mem_localPathBlock.mp (canonicalPathPieces_mem.mp forward.1)).2
  have onJ := (mem_localPathBlock.mp (canonicalPathPieces_mem.mp backward.2.1)).2
  have blockEq : i.snd.val=j.snd.val := by
    change (widthCanonicalRow (paths j.fst)).idxOf x/L=j.snd.val at onJ
    rw [aligned] at onJ
    exact onI.symm.trans onJ
  let test (v : Fin n) := decide ((widthCanonicalRow (paths i.fst)).idxOf v/L=i.snd.val)
  have testJ : (fun v : Fin n => decide ((widthCanonicalRow (paths j.fst)).idxOf v/L=j.snd.val))=test :=
    funext (fun v => by simp only [aligned,← blockEq,test])
  change ((paths j.fst).filter _)=((paths i.fst).filter test).reverse
  rw [testJ]
  exact (congrArg (fun row => row.filter test) reverseRow).trans List.filter_reverse

/-- A fitted path family with opposite comparisons confined to groups
of size at most two can be split at vertices and peeled within the original
budgets. The path widths and mass are measured against the original input. -/
theorem regularization_list_frozen_half_five_of_grouped_rows {I : Type*}
    [LinearOrder I] [Fintype I] {n p M : ℕ} (pieces : I → List (Fin n))
    (pieceSimple : ∀ i, (pieces i).Nodup) (piecesFree : HalfBridgeFree (Before pieces) 5)
    (group : I → I)
    (together : ∀ ⦃i j x y⦄, Before pieces i x y → Before pieces j y x → group i = group j)
    (small : ∀ g, ((univ : Finset I).filter (fun i => group i = g)).card ≤ 2)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (pathsFit : Fintype.card I ≤ p) (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (enough : 29 * M ≤ 31 * ∑ i, (pieces i).length) (total : ∑ i, (pieces i).length ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let D := 4 * M / n
  let R := D / 2
  let copies := widthGroupedRows pieces group R
  let sets := fun i => (copies i).toFinset
  let K := ∑ i : I, (copies i).length
  have copiesFree : HalfBridgeFree (Before copies) 5 :=
    widthGroupedRows_halfFive pieces pieceSimple piecesFree group R
      (fun {_ _ _ _} x y => together x y)
  have copySimple (i : I) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((widthGroupedRows_project pieces group R i).symm ▸ pieceSimple i)
  have sameLength (i : I) : (copies i).length=(pieces i).length := by
    let project (v : GroupedWidthVertex pieces group R) := v.fst
    calc
      (copies i).length = ((copies i).map project).length := (List.length_map (f := project)).symm
      _ = (pieces i).length := congrArg List.length (widthGroupedRows_project pieces group R i)
  have cardMass : (∑ i : I, (sets i).card)=K :=
    sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (copySimple i))
  have Kcount : K = ∑ i, (pieces i).length :=
    sum_congr rfl (fun i _ => sameLength i)
  have heavy : 29 * M ≤ 31 * K := Kcount ▸ enough
  have limit : K ≤ M := Kcount ▸ total
  have room : M≤R*n := by
    have floor := four_average_width_product hn (M := M)
    change 4*M<D*n+n at floor
    have block : D≤2*R+1 := by
      have div := Nat.mod_add_div D 2
      have bound : D%2<2 := Nat.mod_lt _ (by decide)
      change D%2+2*R=D at div
      omega
    have paid : D*n≤2*(R*n)+n := calc
      _ ≤ (2*R+1)*n := Nat.mul_le_mul_right _ block
      _ = _ := by ring
    omega
  have Mpos : 0<M := hn.trans_le dense
  have Rpos : 0<R := by
    by_contra! absent
    rw [Nat.eq_zero_of_le_zero absent,zero_mul] at room
    omega
  obtain ⟨degree,full,profile,remainder⟩ := widthGroupedRows_block_profile pieces group Rpos small
  have rest : (univ \ full).card≤n := by simpa only [Fintype.card_fin] using remainder.le
  have fits : (∑ i : I, (sets i).card)≤R*n := cardMass ▸ limit.trans room
  obtain ⟨A,verticesFit,loss,quad,conserved⟩ :=
    trim_full_vertex_blocks_quadratic_of_lower_bound sets full Rpos profile rest fits
  rw [rectanglePaths_univ_rows_mass,cardMass] at conserved
  change 4*(R*n)*loss≤(∑ i : I, (sets i).card)^2 at quad
  rw [cardMass] at quad
  have lossBound : 4*loss≤M := by
    apply (Nat.mul_le_mul_left_iff Mpos).mp
    calc
      M*(4*loss) ≤ (R*n)*(4*loss) := Nat.mul_le_mul_right _ room
      _ = 4*(R*n)*loss := by ring
      _ ≤ K^2 := quad
      _ ≤ M^2 := Nat.pow_le_pow_left limit _
      _ = M*M := by ring
  have length (i : I) : (copies i).length ≤ 4 * M / p := by
    rw [sameLength]
    exact width i
  have degreeCap (v : GroupedWidthVertex pieces group R) : (occurrences sets v).card≤D :=
    (degree v).trans (Nat.mul_div_le D 2)
  refine regularization_list_frozen_after_kept_vertices (half := true) (k := 5)
    copies copySimple copiesFree hn hp dense long (by decide) A verticesFit
    pathsFit length degreeCap limit ?_
  change (M:ℝ)/8 ≤ ((∑ v ∈ A, (occurrences sets v).card : ℕ):ℝ)
    -(M:ℝ)/(4*(n:ℝ))*A.card-(M:ℝ)/(4*(p:ℝ))*(Fintype.card I:ℝ)
  have vFee : (M:ℝ)/(4*(n:ℝ))*A.card ≤ (M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(n:ℝ))*(n:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr verticesFit) (by positivity)
    _ = _ := by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']
  have pFee : (M:ℝ)/(4*(p:ℝ))*(Fintype.card I) ≤ (M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(p:ℝ))*(p:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pathsFit) (by positivity)
    _ = _ := by field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne']
  have big : 29*(M:ℝ)≤31*(K:ℝ) := by exact_mod_cast heavy
  have few : 4*(loss:ℝ)≤(M:ℝ) := by exact_mod_cast lossBound
  have sumEq : ((∑ v ∈ A, (occurrences sets v).card : ℕ):ℝ)+(loss:ℝ)=(K:ℝ) := by
    exact_mod_cast conserved
  linarith only [vFee,pFee,big,few,sumEq,Nat.cast_nonneg (α := ℝ) M]

/-- The original-average factor-four caps hold at half cutoff five
when every opposite comparison comes from complete reverse rows.
The original budgets and at least one eighth of the mass are retained. -/
theorem regularization_list_frozen_half_five_of_complete_reversals {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (complete : CompleteReverseComparisons paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  by_cases many : 8*max n p≤M
  · have pDense : 8*p≤M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans many
    obtain ⟨B,pathsFit,enough⟩ := trimCanonicalPathPieces_at_original_width paths simple hp pDense
    let pieces (i : B) := canonicalPathPieces paths L i.val
    have pieceSimple (i : B) : (pieces i).Nodup :=
      (canonicalPathPieces_sublist paths L i.val).nodup (simple i.val.fst)
    have piecesFree : HalfBridgeFree (Before pieces) 5 := by
      intro d cutoff b earlier
      exact canonicalPathPieces_halfFive paths simple free complete L cutoff
        (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step)) earlier
    have piecesComplete : CompleteReverseComparisons pieces :=
      fun {_ _ _ _} x y => canonicalPathPieces_completeReverseComparisons paths simple complete L x y
    let group := reverseWidthGroup pieces
    have count : (∑ i : B, (pieces i).length) =
        ∑ i ∈ B, (canonicalPathPieces paths L i).length :=
      sum_attach B (fun i => (canonicalPathPieces paths L i).length)
    have width (i : B) : (pieces i).length ≤ L := by
      change (canonicalPathPieces paths L i.val).length ≤ L
      rw [canonicalPathPieces_length]
      exact localPathBlock_length _ (widthCanonicalRow_simple (simple i.val.fst))
        (four_average_width hp long).1 _
    have total : (∑ i : B, (pieces i).length) ≤ M := by
      rw [count]
      calc
        _ ≤ ∑ i, (canonicalPathPieces paths L i).length := sum_le_sum_of_subset (subset_univ B)
        _ = ∑ i, (widthCanonicalRow (paths i)).length := by
          simp only [canonicalPathPieces_length, splitListPaths_size
            (fun i => widthCanonicalRow (paths i)) (fun i => widthCanonicalRow_simple (simple i))]
        _ = M := by simp [M]
    refine regularization_list_frozen_half_five_of_grouped_rows pieces pieceSimple piecesFree group
      (fun {_ _ _ _} x y => reverseWidthGroup_eq_of_opposite pieces piecesComplete x y)
      (reverseWidthGroup_fiber_le_two pieces pieceSimple piecesFree)
      hn hp dense long ((Fintype.card_coe B).le.trans pathsFit) width ?_ total
    rwa [count]
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by decide) hn hp dense long (by omega)
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ bound b _ => (allowed bound).false b,lower,upper,caps⟩

/-- The complete-reversal cleaning also gives distinct nonempty rows
with the same original-average mass guarantee. -/
theorem regularization_literal_frozen_half_five_of_complete_reversals {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (complete : CompleteReverseComparisons paths) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_complete_reversals
        paths (fun i => (valid i).2) free complete hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
