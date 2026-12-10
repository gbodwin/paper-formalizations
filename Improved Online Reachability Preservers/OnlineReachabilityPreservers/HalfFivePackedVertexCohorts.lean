import OnlineReachabilityPreservers.FrozenQuadraticTrimming
import OnlineReachabilityPreservers.HalfFiveDynamicOppositeRepair
import OnlineReachabilityPreservers.HalfFivePartnerForestRepair
import OnlineReachabilityPreservers.IncidenceComponentPacking

/-! Pack the one- and two-incidence opposite cohorts at their actual
weights to reduce the original-budget degree fitting charge. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

section Cohorts

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

/-- On the rows occupying a label, join the two rows of each opposite pair. -/
def oppositeCohortGraph (rows : I → List V) (v : V) :
    SimpleGraph (occurrences (fun i => (rows i).toFinset) v) where
  Adj i j := OppositeAtVertex rows v i.val j.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne_rows rfl⟩

omit [Fintype V] in
theorem oppositeCohortGraph_components_card_le_two {rows : I → List V}
    (unique : UniqueOppositePartnersAtVertices rows) (v : V)
    (c : (oppositeCohortGraph rows v).ConnectedComponent) :
    (packingComponentVertices (oppositeCohortGraph rows v) c).card ≤ 2 := by
  classical
  let G := oppositeCohortGraph rows v
  have noOtherReachable {a b : occurrences (fun i => (rows i).toFinset) v}
      (walk : G.Walk a b) : a = b ∨ G.Adj a b := by
    induction walk with
    | nil => exact Or.inl rfl
    | cons step rest induction =>
        rcases induction with same | next
        · exact Or.inr (same ▸ step)
        · exact Or.inl (Subtype.ext (unique step.symm next))
  refine ConnectedComponent.ind ?_ c
  intro root
  have sameOrNeighbor {a} (on : a ∈ packingComponentVertices G (G.connectedComponentMk root)) :
      root = a ∨ G.Adj root a := by
    obtain ⟨walk⟩ := ConnectedComponent.exact ((mem_packingComponentVertices.mp on).symm)
    exact noOtherReachable walk
  by_cases adjacent : ∃ b, G.Adj root b
  · obtain ⟨b,link⟩ := adjacent
    have contained : packingComponentVertices G (G.connectedComponentMk root) ⊆ {root,b} := by
      intro a on
      rcases sameOrNeighbor on with eq | edge
      · exact mem_insert.mpr (Or.inl eq.symm)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Subtype.ext (unique edge link))))
    exact (card_le_card contained).trans ((card_insert_le _ _).trans (by simp))
  · have contained : packingComponentVertices G (G.connectedComponentMk root) ⊆ {root} := by
      intro a on
      exact mem_singleton.mpr ((sameOrNeighbor on).resolve_right (fun edge => adjacent ⟨a,edge⟩)).symm
    exact (card_le_card contained).trans (by simp)

abbrev OppositeCohortCopy (rows : I → List V) (width : ℕ) :=
  Σₗ v : V, Fin (packedComponentBins (oppositeCohortGraph rows v) width).length

private noncomputable def oppositeCohortCopyOf (rows : I → List V) (width : ℕ)
    (i : I) (v : {v // v ∈ rows i}) : OppositeCohortCopy rows width :=
  ⟨v.val,packedComponentIndex (oppositeCohortGraph rows v.val) width
    ⟨i, mem_occurrences.mpr (List.mem_toFinset.mpr v.property)⟩⟩

/-- Pack each opposite cohort whole, counting its one or two incidences toward the width. -/
noncomputable def oppositeCohortCopiedRows (rows : I → List V) (width : ℕ)
    (i : I) : List (OppositeCohortCopy rows width) :=
  (rows i).attach.map (oppositeCohortCopyOf rows width i)

omit [LinearOrder I] [Fintype V] in
theorem oppositeCohortCopiedRows_project (rows : I → List V) (width : ℕ) (i : I) :
    ((oppositeCohortCopiedRows rows width i).map
      (fun v : OppositeCohortCopy rows width => v.fst)) = rows i := by
  unfold oppositeCohortCopiedRows
  rw [List.map_map]
  exact List.attach_map_subtype_val _

omit [LinearOrder I] [Fintype V] in
private theorem mem_oppositeCohortCopiedRows {rows : I → List V} {width : ℕ} {i : I}
    {u : OppositeCohortCopy rows width} :
    u ∈ oppositeCohortCopiedRows rows width i ↔
      ∃ h : i ∈ occurrences (fun j => (rows j).toFinset) u.fst,
        packedComponentIndex (oppositeCohortGraph rows u.fst) width ⟨i,h⟩ = u.snd := by
  constructor
  · intro on
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp on
    exact ⟨_,rfl⟩
  · obtain ⟨v,bin⟩ := u
    rintro ⟨on,tag⟩
    let original : {v // v ∈ rows i} := ⟨v,List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (rows j).toFinset)).mp on)⟩
    exact List.mem_map.mpr ⟨original,List.mem_attach _ _,congrArg (Sigma.mk v) tag⟩

omit [Fintype V] in
theorem oppositeCohortCopiedRows_halfFive {rows : I → List V} (width : ℕ)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5) :
    HalfBridgeFree (Before (oppositeCohortCopiedRows rows width)) 5 := by
  let copies := oppositeCohortCopiedRows rows width
  let project : OppositeCohortCopy rows width → V := Sigma.fst
  have step {i x y} (given : Before copies i x y) : Before rows i (project x) (project y) := by
    have safe := listBefore_map project ((oppositeCohortCopiedRows_project rows width i).symm ▸ simple i) given
    have projected : (fun j => (copies j).map project) = rows :=
      funext (oppositeCohortCopiedRows_project rows width)
    change Before (fun j => (copies j).map project) i (project x) (project y) at safe
    rwa [projected] at safe
  refine free.split_list_vertices_five_of_no_split_return project (fun {_ _ _} => step) ?_
  rintro i j ⟨v,x⟩ y ⟨w,z⟩ a b eq
  change v = w at eq
  subst w
  obtain ⟨left,tagLeft⟩ := mem_oppositeCohortCopiedRows.mp a.1
  obtain ⟨right,tagRight⟩ := mem_oppositeCohortCopiedRows.mp b.2.1
  let G := oppositeCohortGraph rows v
  have adj : G.Adj ⟨i,left⟩ ⟨j,right⟩ := ⟨project y,Or.inl ⟨step a,step b⟩⟩
  have tags := packedComponentIndex_eq_of_component_eq G width
    (ConnectedComponent.connectedComponentMk_eq_of_adj adj)
  exact congrArg (Sigma.mk v) (tagLeft.symm.trans (tags.trans tagRight))

omit [Fintype V] in
theorem oppositeCohortCopiedRows_degree_eq_bin_length (rows : I → List V) (width : ℕ)
    (v : OppositeCohortCopy rows width) :
    (occurrences (fun i => (oppositeCohortCopiedRows rows width i).toFinset) v).card =
      ((packedComponentBins (oppositeCohortGraph rows v.fst) width)[v.snd]).length := by
  classical
  let G := oppositeCohortGraph rows v.fst
  let bin := (packedComponentBins G width)[v.snd]
  have shape : occurrences (fun i => (oppositeCohortCopiedRows rows width i).toFinset) v =
      bin.toFinset.image Subtype.val := by
    ext i
    rw [mem_occurrences,List.mem_toFinset,mem_oppositeCohortCopiedRows,mem_image]
    constructor
    · rintro ⟨on,tag⟩
      exact ⟨⟨i,on⟩,List.mem_toFinset.mpr ((packedComponentIndex_eq_iff_mem G width _ _).mp tag),rfl⟩
    · rintro ⟨⟨j,on⟩,atBin,rfl⟩
      exact ⟨on,(packedComponentIndex_eq_iff_mem G width _ _).mpr (List.mem_toFinset.mp atBin)⟩
  rw [shape,card_image_of_injective _ Subtype.val_injective]
  exact List.toFinset_card_of_nodup (packedComponentBin_nodup G width v.snd)

theorem oppositeCohortCopiedRows_profile {rows : I → List V} (width : ℕ)
    (wide : 2 ≤ width) (unique : UniqueOppositePartnersAtVertices rows) :
    let sets := fun i => (oppositeCohortCopiedRows rows width i).toFinset
    (∀ v, (occurrences sets v).card ≤ width) ∧
      ∃ full : Finset (OppositeCohortCopy rows width),
        (∀ v ∈ full, width-1 ≤ (occurrences sets v).card) ∧
        (univ \ full).card ≤ Fintype.card V := by
  classical
  have profiles (v : OppositeCohortCopy rows width) :=
    packedComponentBin_profile (oppositeCohortGraph rows v.fst) wide
      (oppositeCohortGraph_components_card_le_two unique v.fst) v.snd
  let full : Finset (OppositeCohortCopy rows width) := univ.filter fun v => v.snd.val ≠ 0
  refine ⟨fun v => (oppositeCohortCopiedRows_degree_eq_bin_length rows width v).trans_le (profiles v).1,
    full,?_,?_⟩
  · intro v on
    rw [oppositeCohortCopiedRows_degree_eq_bin_length]
    have filled := (profiles v).2 (mem_filter.mp on).2
    exact (by omega : width-1 ≤ width-2+1).trans filled
  · calc
      _ ≤ (univ : Finset V).card := by
        apply card_le_card_of_injOn Sigma.fst (fun _ _ => mem_univ _)
        rintro ⟨v,i⟩ left ⟨w,j⟩ right eq
        change v = w at eq
        subst w
        have first : i.val = 0 := by
          by_contra absent
          exact (mem_sdiff.mp left).2 (mem_filter.mpr ⟨mem_univ _,absent⟩)
        have second : j.val = 0 := by
          by_contra absent
          exact (mem_sdiff.mp right).2 (mem_filter.mpr ⟨mem_univ _,absent⟩)
        exact congrArg (Sigma.mk v) (Fin.ext (first.trans second.symm))
      _ = _ := card_univ

end Cohorts

private theorem denseCohortDegree_capacity {n M : ℕ} (hn : 0 < n) (dense : 8*n ≤ M) :
    15*M ≤ 4*((4*M/n-1)*n) := by
  let D := 4*M/n
  have wide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have width := four_average_width_product hn (M := M)
  change 4*M < D*n+n at width
  have account : D*n = (D-1)*n+n := by
    rw [← Nat.succ_mul,show (D-1).succ = D by omega]
  change 15*M ≤ 4*((D-1)*n)
  omega

private theorem packed_vertex_fit_margin {M K R a b : ℕ} (positive : 0 < M)
    (lower : 9*M ≤ 16*K) (upper : K ≤ M) (captured : K ≤ R+(a+b))
    (vertex : 15*M*a ≤ K^2) (path : 8*M*b ≤ K^2) :
    (1000+2)*M ≤ 2*1000*R := by
  have lo : 9*(M:ℝ) ≤ 16*(K:ℝ) := by exact_mod_cast lower
  have hi : (K:ℝ) ≤ (M:ℝ) := by exact_mod_cast upper
  have paidV : 15*(M:ℝ)*(a:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast vertex
  have paidP : 8*(M:ℝ)*(b:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast path
  have kept : (K:ℝ) ≤ (R:ℝ)+((a:ℝ)+(b:ℝ)) := by exact_mod_cast captured
  have comparison := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 1713*(M:ℝ)-368*(K:ℝ) by
    linarith only [hi,Nat.cast_nonneg (α := ℝ) M])
  have scaled := mul_le_mul_of_nonneg_left kept (show 0 ≤ 120*(M:ℝ) by positivity)
  have margin : (120*(M:ℝ))*((1002/2000 : ℝ)*(M:ℝ)) ≤ (120*(M:ℝ))*(R:ℝ) := by
    nlinarith only [comparison,paidV,paidP,scaled,sq_nonneg (M:ℝ)]
  have cancelled := le_of_mul_le_mul_left margin (show 0 < 120*(M:ℝ) by positivity)
  exact_mod_cast (show (1002:ℝ)*(M:ℝ) ≤ 2000*(R:ℝ) by linarith only [cancelled])

/-- Finish half-five fitting from a path profile and the actual weights
of the opposite vertex cohorts. -/
theorem regularization_list_frozen_half_five_of_packed_vertex_and_row_profile {n p M threshold : ℕ}
    {J : Type*} [Fintype J] [LinearOrder J] (pieces : J → List (Fin n))
    (pieceSimple : ∀ i, (pieces i).Nodup) (pieceFree : HalfBridgeFree (Before pieces) 5)
    (pieceUnique : UniqueOppositePartnersAtVertices pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (Dwide : 2 ≤ 4*M/n) (positive : 0 < threshold)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (width : ∀ i, (pieces i).length ≤ 4*M/p)
    (fullI : Finset J) (filledI : ∀ i ∈ fullI, threshold ≤ (pieces i).length)
    (restI : (univ \ fullI).card ≤ p)
    (vertexRoom : (∑ i, (pieces i).length) ≤ (4*M/n-1)*n)
    (pathRoom : (∑ i, (pieces i).length) ≤ threshold*p)
    (paid : let K := ∑ i, (pieces i).length
      ∀ R a b : ℕ, K ≤ R+(a+b) → 4*((4*M/n-1)*n)*a ≤ K^2 → 4*(threshold*p)*b ≤ K^2 →
        (1000+2)*M ≤ 2*1000*R) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let D := 4*M/n
  let copies := oppositeCohortCopiedRows pieces D
  have copySimple (i : J) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((oppositeCohortCopiedRows_project pieces D i).symm ▸ pieceSimple i)
  have copyLength (i : J) : (copies i).length = (pieces i).length := by
    simpa only [List.length_map] using congrArg List.length (oppositeCohortCopiedRows_project pieces D i)
  have copyMass : ∑ i : J, (copies i).length = ∑ i, (pieces i).length :=
    sum_congr rfl (fun i _ => copyLength i)
  have copyFree := oppositeCohortCopiedRows_halfFive D pieceSimple pieceFree
  obtain ⟨degree,fullV,filledV,restV⟩ := oppositeCohortCopiedRows_profile D Dwide pieceUnique
  refine regularization_list_frozen_after_threshold_profile_trim_of_loss (half := true) (k := 5)
    (retention := 1000) (degreeThreshold := D-1) (pathThreshold := threshold) copies copySimple copyFree
    hn hp dense long (fun i => (copyLength i).trans_le (width i)) degree (copyMass.trans_le upper)
    fullV fullI (show 0 < D-1 by omega) positive filledV ?_ (fun i on => (copyLength i).trans_ge (filledI i on))
    restI (copyMass.trans_le vertexRoom) (copyMass.trans_le pathRoom) ?_
  · convert restV using 2
    · ext v
      simp only [mem_sdiff]
    · exact (Fintype.card_fin n).symm
  · simpa only [copyMass] using paid

/-- Weighting the two-row cohorts by their number of incidences fills each
completed degree bin to within one incidence of its width. With the existing
path profile, a partner-unique repair of nine sixteenths suffices. -/
theorem regularization_list_frozen_half_five_of_dense_packed_vertex_cohorts {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (denseVertices : 8*n ≤ M) (denseRows : 8*p ≤ M)
    (lower : 9*M ≤ 16*(∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let L := 4*M/p
  let D := 4*M/n
  have nFit : n ≤ M := by omega
  have pFit : p ≤ M := by omega
  have Lpos : 0 < L := (four_average_width hp pFit).1
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  obtain ⟨sizes,pieces,pieceSimple,pieceFree,pieceUnique,width,mass,remainder⟩ :=
    split_of_local_opposite_partners_with_profile rows simple free unique Lpos
  let J := Σₗ i : Fin p, Fin (sizes i)
  let fullI : Finset J := univ.filter fun i => L/2 < (pieces i).length
  have restI : (univ \ fullI).card ≤ p := by
    have same : univ \ fullI = univ.filter (fun i => (pieces i).length ≤ L/2) := by
      ext i
      simp [fullI]
    rwa [same]
  have capacityV : 15*M ≤ 4*((D-1)*n) := denseCohortDegree_capacity hn denseVertices
  have capacityI : 2*M ≤ (L/2+1)*p := half_average_width_capacity hp
  have pieceUpper := mass.trans_le upper
  refine regularization_list_frozen_half_five_of_packed_vertex_and_row_profile (threshold := L/2+1) pieces pieceSimple pieceFree
    pieceUnique hn hp nFit pFit Dwide (Nat.succ_pos _) pieceUpper width fullI
    (fun i on => Nat.succ_le_of_lt (mem_filter.mp on).2) restI (pieceUpper.trans (show M ≤ (D-1)*n by omega)) (pieceUpper.trans (show M ≤ (L/2+1)*p by omega)) ?_
  dsimp only
  intro R a b captured lostV lostI
  have vertex : 15*M*a ≤ (∑ i : J, (pieces i).length)^2 :=
    (Nat.mul_le_mul_right a capacityV).trans lostV
  have path : 8*M*b ≤ (∑ i : J, (pieces i).length)^2 := by
    calc
      _ = 4*(2*M)*b := by ring
      _ ≤ 4*((L/2+1)*p)*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left _ capacityI)
      _ ≤ _ := lostI
  rw [mass] at captured vertex path
  exact packed_vertex_fit_margin (hn.trans_le nFit) lower upper captured vertex path


/-- Fit within the original budgets and all four original-average caps
when a partner-unique sublist keeps nine sixteenths of the incidences. -/
theorem regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 9*(∑ i, (rows i).length) ≤ 16*(∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ ok bridge _ => (allowed ok).false bridge,by omega,upper,caps⟩
  · obtain ⟨kept,sub,unique,mass⟩ := repair
    have nRoom : 8*n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    have pRoom : 8*p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
    exact regularization_list_frozen_half_five_of_dense_packed_vertex_cohorts kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hn hp nRoom pRoom mass (sum_le_sum fun i _ => (sub i).length_le)

/-- Opposite pairs sharing up to three labels need no additional marking
or nonempty-row charge. A small total overlap excess also suffices. -/
theorem regularization_list_frozen_half_five_of_packed_opposite_overlap {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : (∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3) ∨
      8*oppositePairOverlapExcess rows ≤ 3*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  rcases paid with bounded | excess
  · obtain ⟨kept,sub,unique,retained⟩ := exists_partner_repair_of_bounded_opposite_pairs
      rows simple freeThree 2 bounded
    change 4*(∑ i, (rows i).length) ≤ 7*(∑ i, (kept i).length) at retained
    exact ⟨kept,sub,unique,by omega⟩
  · obtain ⟨kept,sub,unique,retained⟩ := exists_partner_repair_with_overlap_excess rows simple freeThree
    exact ⟨kept,sub,unique,by omega⟩

/-- The packed-opposite-overlap criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_packed_opposite_overlap {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : (∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 3) ∨
      8*oppositePairOverlapExcess rows ≤ 3*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 1000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 1000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_packed_opposite_overlap rows
        (fun i => (valid i).2) free hn hp dense long paid)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

end OnlineReachabilityPreservers
