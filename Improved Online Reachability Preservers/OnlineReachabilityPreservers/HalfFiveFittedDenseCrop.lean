import OnlineReachabilityPreservers.HalfFiveWidthReturnHitting

/-! Fit the original path and degree widths before paying the four-cell return charge. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- The incidence mass of a fitted support is the mass of the same
rectangle in the fixed copies. Each row has only one copy of any label. -/
theorem fittedWidthSupport_card_eq_intersections {n p D L : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (B : Finset (ListBlockIndex paths L))
    (A : Finset (ListVertexBlockIndex (fun i : B => splitListPaths paths L i.val) D)) :
    let raw (i : B) := splitListPaths paths L i.val
    (fittedWidthSupport paths D L B A).card = ∑ i : B, ((splitListVertices raw D i).toFinset ∩ A).card := by
  classical
  let raw (i : B) := splitListPaths paths L i.val
  let V := ListVertexBlockIndex raw D
  let copies := splitListVertices raw D
  let cells := (pieceIncidences copies univ).filter fun a => a.2∈A
  let project (a : B × V) : ListBlockIndex paths L × Fin n := (a.1.val,a.2.fst)
  let cropped (i : B) := (copies i).filter fun v => decide (v∈A)
  have rawSimple (i : B) : (raw i).Nodup := List.filter_sublist.nodup (simple i.val.fst)
  have copiedSimple (i : B) : (copies i).Nodup := splitListVertices_simple raw D i (rawSimple i)
  have croppedSimple (i : B) : (cropped i).Nodup := List.filter_sublist.nodup (copiedSimple i)
  have inj : Set.InjOn project cells := by
    rintro ⟨i,v⟩ left ⟨j,w⟩ right eq
    have same : i=j := Subtype.ext (congrArg Prod.fst eq)
    subst j
    have seen : ((copies i).map (·.fst)).Nodup := by
      change ((splitListVertices raw D i).map (·.fst)).Nodup
      rw [splitListVertices_project]
      exact rawSimple i
    exact Prod.ext rfl (List.inj_on_of_nodup_map seen
      (mem_pieceIncidences.mp (mem_filter.mp left).1).2
      (mem_pieceIncidences.mp (mem_filter.mp right).1).2 (congrArg Prod.snd eq))
  have count : cells=pieceIncidences cropped univ := by
    ext ⟨i,v⟩
    simp [cells,mem_pieceIncidences,cropped]
  change (cells.image project).card = ∑ i : B, ((copies i).toFinset ∩ A).card
  rw [card_image_of_injOn inj,count,pieceIncidences_card croppedSimple]
  refine sum_congr rfl fun i _ => ?_
  rw [← List.toFinset_card_of_nodup (croppedSimple i)]
  congr 1
  ext x
  simp [cropped]

/-- Once path pieces retain at least 29M/31, fitting the original degree
budget on their fixed copies keeps at least 27M/31. -/
theorem exists_dense_fitted_vertex_support {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (hn : 0<n)
    (dense : 8*n ≤ ∑ i, (paths i).length)
    (B : Finset (ListBlockIndex paths (4*(∑ i, (paths i).length)/p)))
    (enough : 29*(∑ i, (paths i).length) ≤
      31*(∑ i ∈ B, (splitListPaths paths (4*(∑ i, (paths i).length)/p) i).length)) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    let L := 4*M/p
    ∃ A : Finset (ListVertexBlockIndex (fun i : B => splitListPaths paths L i.val) D),
      A.card≤n ∧ 27*M≤31*(fittedWidthSupport paths D L B A).card := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  have nDense : 8*n≤M := dense
  have nFits : n≤M := by omega
  have Mpos := hn.trans_le nFits
  have dPos : 0<D := (four_average_width hn nFits).1
  have capacity : 31*M≤8*(D*n) := by
    have floor := four_average_width_product hn (M := M)
    change 4*M<D*n+n at floor
    omega
  let raw (i : B) := splitListPaths paths L i.val
  let copies := splitListVertices raw D
  let sets (i : B) := (copies i).toFinset
  let K := ∑ i : B, (sets i).card
  let omitted := ∑ i ∈ univ \ B, (splitListPaths paths L i).length
  have Kcount : K = ∑ i ∈ B, (splitListPaths paths L i).length := by
    calc
      _ = ∑ i : B, (copies i).length :=
        sum_congr rfl (fun i _ => List.toFinset_card_of_nodup
          (splitListVertices_simple raw D i (List.filter_sublist.nodup (simple i.val.fst))))
      _ = ∑ i : B, (raw i).length := sum_congr rfl fun i _ => splitListVertices_length raw D i
      _ = _ := sum_attach B (fun i => (splitListPaths paths L i).length)
  have rowCount : omitted+K=M := by
    rw [Kcount,show omitted = ∑ i ∈ univ \ B, (splitListPaths paths L i).length from rfl,
      sum_sdiff (subset_univ B),splitListPaths_size paths simple L]
  have fit : K≤D*n := by omega
  obtain ⟨full,degree,remainder⟩ := splitListVertices_full_block_profile raw dPos
  have left : (univ \ full).card≤n := by simpa only [Fintype.card_fin] using remainder.le
  obtain ⟨A,verticesFit,loss,trim,kept⟩ := trim_full_vertex_blocks_quadratic sets full dPos degree left fit
  change 4*(D*n)*loss≤K^2 at trim
  have vertexLoss : 31*loss≤2*M := by
    apply (Nat.mul_le_mul_left_iff Mpos).mp
    calc
      _ = (31*M)*loss := by ring
      _ ≤ (8*(D*n))*loss := Nat.mul_le_mul_right _ capacity
      _ = 2*(4*(D*n)*loss) := by ring
      _ ≤ 2*K^2 := Nat.mul_le_mul_left _ trim
      _ ≤ 2*M^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : K≤M) _)
      _ = _ := by ring
  have counted : (fittedWidthSupport paths D L B A).card+loss=K := by
    rw [fittedWidthSupport_card_eq_intersections paths simple]
    have index : (∑ i : (univ : Finset B), (rectanglePaths sets A univ i).card)
        = ∑ i : B, ((sets i) ∩ A).card := by
      rw [rectanglePaths_univ_rows_mass,← sum_occurrences (fun i => sets i ∩ A)]
      calc
        _ = ∑ v, if v∈A then (occurrences sets v).card else 0 := by
          rw [← sum_filter]
          congr 1
          ext v
          simp
        _ = _ := by
          apply sum_congr rfl
          intro v _
          by_cases on : v∈A
          · rw [ite_eq_left on]
            congr 1
            ext i
            simp [mem_occurrences,on]
          · rw [ite_eq_right on,eq_comm,card_eq_zero]
            ext i
            simp [mem_occurrences,on]
    rw [index] at kept
    exact kept
  change 29*M≤31*(∑ i ∈ B, (splitListPaths paths L i).length) at enough
  rw [← Kcount] at enough
  refine ⟨A,verticesFit,?_⟩
  change 27*M≤31*(fittedWidthSupport paths D L B A).card
  omega

/-- Fit both original widths, keeping at least 27M/31 occupied incidences
before repairing the crossings. -/
theorem exists_dense_fitted_width_support {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (hn : 0<n) (hp : 0<p)
    (dense : 8*max n p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    let L := 4*M/p
    ∃ (B : Finset (ListBlockIndex paths L))
      (A : Finset (ListVertexBlockIndex (fun i : B => splitListPaths paths L i.val) D)),
      B.card≤p ∧ A.card≤n ∧ 29*M≤31*(∑ i ∈ B, (splitListPaths paths L i).length) ∧
      27*M≤31*(fittedWidthSupport paths D L B A).card := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  have nDense : 8*n≤M := (Nat.mul_le_mul_left 8 (le_max_left n p)).trans dense
  have pDense : 8*p≤M := (Nat.mul_le_mul_left 8 (le_max_right n p)).trans dense
  obtain ⟨B,pathsFit,rowLoss⟩ := trimSplitListPaths_at_original_width paths simple hp pDense
  have partition : (∑ i ∈ univ \ B, (splitListPaths paths L i).length)
      +(∑ i ∈ B, (splitListPaths paths L i).length)=M := by
    rw [sum_sdiff (subset_univ B),splitListPaths_size paths simple L]
  change 31*(∑ i ∈ univ \ B, (splitListPaths paths L i).length)≤2*M at rowLoss
  have enough : 29*M≤31*(∑ i ∈ B, (splitListPaths paths L i).length) := by omega
  obtain ⟨A,verticesFit,kept⟩ := exists_dense_fitted_vertex_support paths simple hn nDense B enough
  exact ⟨B,A,pathsFit,verticesFit,enough,kept⟩

/-- Further restricting the occupied support does not create four-cell
constraints on fixed path pieces and degree copies. -/
theorem supportedWidthReturnSets_mono {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)} {small large : Finset (ListBlockIndex paths L × Fin n)}
    (sub : small⊆large) :
    supportedWidthReturnSets paths D L B small ⊆ supportedWidthReturnSets paths D L B large := by
  classical
  intro q on
  obtain ⟨chosen,condition⟩ := mem_filter.mp on
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp chosen).1.trans sub,(mem_powersetCard.mp chosen).2⟩,condition⟩

/-- On a dense input it suffices to choose fitting path pieces retaining
29M/31 with at most 7M/10 return constraints before the vertex crop. -/
def FittedPathReturnBudget {n p : ℕ} (paths : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  ∃ B : Finset (ListBlockIndex paths L),
    B.card≤p ∧ 29*M≤31*(∑ i ∈ B, (splitListPaths paths L i).length) ∧
    10*(supportedWidthReturnSets paths D L B
      (pieceIncidences (splitListPaths paths L) B)).card≤7*M

/-- The path-only return budget gives a witness keeping M/100.
The two support crops and the four-cell repair fit the original averages. -/
theorem regularization_list_frozen_half_five_of_fitted_path_return_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (guard : 8*max n p≤∑ i, (paths i).length → FittedPathReturnBudget paths) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  by_cases many : 8*max n p ≤ M
  · obtain ⟨B,pathsFit,retained,sparse⟩ := guard many
    have denseN : 8*n≤M := (Nat.mul_le_mul_left 8 (le_max_left n p)).trans many
    obtain ⟨A,verticesFit,keep⟩ := exists_dense_fitted_vertex_support paths simple hn denseN B retained
    let support := fittedWidthSupport paths D L B A
    let family := supportedWidthReturnSets paths D L B support
    have supportIn : support ⊆ pieceIncidences (splitListPaths paths L) B := by
      intro x on
      obtain ⟨⟨i,v⟩,_,rfl⟩ := mem_image.mp on
      exact mem_pieceIncidences.mpr ⟨i.property,
        (mem_pieceIncidences.mp (fittedWidthSupport_subset_occupied on)).2⟩
    have few : 10*family.card≤7*M :=
      (Nat.mul_le_mul_left _ (card_le_card (supportedWidthReturnSets_mono supportIn))).trans sparse
    refine regularization_list_frozen_half_five_of_width_return_hitting
      paths simple free hn hp dense long (by decide) ⟨B,A,pathsFit,verticesFit,?_⟩
    change (M:ℝ)/100+(M:ℝ)/(4*(n:ℝ))*A.card+(M:ℝ)/(4*(p:ℝ))*B.card ≤
      max ((5*(support.card:ℝ)-2*(family.card:ℝ))/6)
        ((12*(support.card:ℝ)-4*(family.card:ℝ))/15)
    have feeA : (M:ℝ)/(4*(n:ℝ))*A.card ≤ (M:ℝ)/4 := calc
      _ ≤ (M:ℝ)/(4*(n:ℝ))*(n:ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr verticesFit) (by positivity)
      _ = _ := by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']
    have feeB : (M:ℝ)/(4*(p:ℝ))*B.card ≤ (M:ℝ)/4 := calc
      _ ≤ (M:ℝ)/(4*(p:ℝ))*(p:ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pathsFit) (by positivity)
      _ = _ := by field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne']
    have massBound : 27*(M:ℝ)≤31*(support.card:ℝ) := by exact_mod_cast keep
    have constraintBound : 10*(family.card:ℝ)≤7*(M:ℝ) := by exact_mod_cast few
    refine le_trans ?_ (le_max_right _ _)
    linarith only [feeA,feeB,massBound,constraintBound,Nat.cast_nonneg (α := ℝ) M]
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by decide) hn hp dense long (by omega)
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ bound b _ => (allowed bound).false b,
      lower.trans (Nat.mul_le_mul_right _ (by decide)),upper,caps⟩

/-- Transfer the path-only return bound to distinct nonempty path systems. -/
theorem regularization_literal_frozen_half_five_of_fitted_path_return_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (guard : 8*max n p≤∑ i, (paths i).length → FittedPathReturnBudget paths) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 100) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_fitted_path_return_budget
        paths (fun i => (valid i).2) free hn hp dense long guard)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
