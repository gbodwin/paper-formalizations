import OnlineReachabilityPreservers.HalfFivePackedVertexCohorts
import OnlineReachabilityPreservers.ShortReturnPiecePacking

/-! Simultaneously pack the opposite cohorts in rows and at vertices
when all remaining row cohorts have bounded size. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Pack a graph on a finite support without separating linked pairs. All
but one part have size at least the width minus the largest component plus one. -/
private theorem cappedPathPartition_of_packed_components {A : Type*} [DecidableEq A]
    (support : Finset A) (G : SimpleGraph support) (linked : A → A → Prop)
    {width bound : ℕ} (fit : bound ≤ width)
    (small : ∀ c, (packingComponentVertices G c).card ≤ bound)
    (sameComponent : ∀ ⦃a b⦄, linked a b → ∃ ha : a ∈ support, ∃ hb : b ∈ support,
      G.connectedComponentMk ⟨a,ha⟩ = G.connectedComponentMk ⟨b,hb⟩) :
    ∃ groups, CappedPathPartition support linked width groups ∧
      ∀ a ∈ groups, ∀ b ∈ groups,
        a.card < width-bound+1 → b.card < width-bound+1 → a = b := by
  classical
  let bins := packedComponentBins G width
  let part (i : Fin bins.length) := bins[i].toFinset.image Subtype.val
  let groups := (univ.image part).erase ∅
  have partSize (i : Fin bins.length) : (part i).card = bins[i].length := by
    change (bins[i].toFinset.image Subtype.val).card = _
    rw [card_image_of_injective _ Subtype.val_injective]
    exact List.toFinset_card_of_nodup (packedComponentBin_nodup G width i)
  have tag (x : support) (i : Fin bins.length) :
      x.val ∈ part i ↔ packedComponentIndex G width x = i := by
    rw [packedComponentIndex_eq_iff_mem]
    constructor
    · intro on
      obtain ⟨y,inBin,eq⟩ := mem_image.mp on
      exact (Subtype.ext eq : y = x) ▸ List.mem_toFinset.mp inBin
    · intro on
      exact mem_image.mpr ⟨x,List.mem_toFinset.mpr on,rfl⟩
  have partSupported (i : Fin bins.length) : part i ⊆ support := by
    intro x on
    obtain ⟨y,_,rfl⟩ := mem_image.mp on
    exact y.property
  have groupPresent (i : Fin bins.length) {x : A} (on : x ∈ part i) : part i ∈ groups := by
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_univ _)⟩
    intro empty
    rw [empty] at on
    exact notMem_empty x on
  have extract {a : Finset A} (on : a ∈ groups) : ∃ i : Fin bins.length, part i = a := by
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_erase.mp on).2
    exact ⟨i,eq⟩
  refine ⟨groups,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · ext x
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨a,on,inside⟩
      obtain ⟨i,rfl⟩ := extract on
      exact partSupported i inside
    · intro on
      let i := packedComponentIndex G width ⟨x,on⟩
      have inside : x ∈ part i := (tag ⟨x,on⟩ i).mpr rfl
      exact ⟨part i,groupPresent i inside,inside⟩
  · intro a ha b hb different
    obtain ⟨i,rfl⟩ := extract ha
    obtain ⟨j,rfl⟩ := extract hb
    apply Finset.disjoint_left.mpr
    intro x xa xb
    let original : support := ⟨x,partSupported i xa⟩
    exact different (congrArg part (((tag original i).mp xa).symm.trans ((tag original j).mp xb)))
  · intro a on
    exact nonempty_iff_ne_empty.mpr (mem_erase.mp on).1
  · intro a on
    obtain ⟨i,rfl⟩ := extract on
    exact (partSize i).trans_le (packedComponentBin_profile G fit small i).1
  · intro x y h
    obtain ⟨hx,hy,same⟩ := sameComponent h
    let i := packedComponentIndex G width ⟨x,hx⟩
    have xIn : x ∈ part i := (tag ⟨x,hx⟩ i).mpr rfl
    have yIn : y ∈ part i :=
      (tag ⟨y,hy⟩ i).mpr (packedComponentIndex_eq_of_component_eq G width same.symm)
    exact ⟨part i,groupPresent i xIn,xIn,yIn⟩
  · intro a ha b hb aSmall bSmall
    obtain ⟨i,rfl⟩ := extract ha
    obtain ⟨j,rfl⟩ := extract hb
    have first {i : Fin bins.length} (short : (part i).card < width-bound+1) : i.val = 0 := by
      by_contra late
      exact (short.not_ge) ((packedComponentBin_profile G fit small i).2 late |>.trans_eq (partSize i).symm)
    exact congrArg part (Fin.ext ((first aSmall).trans (first bSmall).symm))

/-- The local graph joins the endpoints of every comparison that has a reverse row. -/
def oppositeRowCohortGraph {n p : ℕ} (rows : Fin p → List (Fin n)) (i : Fin p) :
    SimpleGraph (rows i).toFinset where
  Adj x y := ∃ j, (Before rows i x.val y.val ∧ Before rows j y.val x.val) ∨
    (Before rows i y.val x.val ∧ Before rows j x.val y.val)
  symm := ⟨fun _ _ ⟨j,h⟩ => ⟨j,h.symm⟩⟩
  loopless := ⟨fun _ ⟨_,h⟩ => h.elim (fun h => listBefore_ne h.1 rfl) (fun h => listBefore_ne h.1 rfl)⟩

theorem oppositeRowCohortGraph_small {n p bound : ℕ} (rows : Fin p → List (Fin n))
    (unique : UniqueOppositePartnersAtVertices rows) (pos : 0 < bound)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ bound) (i : Fin p)
    (c : (oppositeRowCohortGraph rows i).ConnectedComponent) :
    (packingComponentVertices (oppositeRowCohortGraph rows i) c).card ≤ bound := by
  classical
  let G := oppositeRowCohortGraph rows i
  obtain ⟨parts,partition⟩ := exists_capped_path_partition_of_local_opposite_partners rows unique pos bounded i
  refine ConnectedComponent.ind ?_ c
  intro root
  have present : root.val ∈ parts.biUnion id := partition.cover.symm ▸ root.property
  obtain ⟨part,onPart,hasRoot⟩ := mem_biUnion.mp present
  have along {x y : (rows i).toFinset} (walk : G.Walk x y) (on : x.val ∈ part) : y.val ∈ part := by
    induction walk with
    | nil => exact on
    | @cons a b c step tail ih =>
        obtain ⟨other,member,source,target⟩ : ∃ other ∈ parts, a.val ∈ other ∧ b.val ∈ other := by
          obtain ⟨j,forward | backward⟩ := step
          · exact partition.together ⟨j,forward⟩
          · obtain ⟨other,member,target,source⟩ := partition.together ⟨j,backward⟩
            exact ⟨other,member,source,target⟩
        have same : part = other := by
          by_contra distinct
          exact Finset.disjoint_left.mp (partition.apart onPart member distinct) on source
        exact ih (same.symm ▸ target)
  have contained : (packingComponentVertices G (G.connectedComponentMk root)).card ≤ part.card := by
    apply card_le_card_of_injOn Subtype.val
    · intro a on
      obtain ⟨walk⟩ := ConnectedComponent.exact ((mem_packingComponentVertices.mp on).symm)
      exact along walk hasRoot
    · exact Subtype.val_injective.injOn
  exact contained.trans (partition.fits part onPart)

/-- Pack bounded opposite row cohorts into nearly full bins without changing the comparisons. -/
theorem split_half_five_of_bounded_partner_cohorts {n p L bound : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < bound) (fits : bound ≤ L)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ bound) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      UniqueOppositePartnersAtVertices pieces ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      ({i ∈ univ | (pieces i).length < L-bound+1} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  let links (i : Fin p) (x y : Fin n) := ∃ j, Before rows i x y ∧ Before rows j y x
  have pools (i : Fin p) := cappedPathPartition_of_packed_components (rows i).toFinset
    (oppositeRowCohortGraph rows i) (links i) fits (oppositeRowCohortGraph_small rows unique positive bounded i)
    (by
      rintro x y ⟨j,forward,backward⟩
      exact ⟨List.mem_toFinset.mpr forward.1,List.mem_toFinset.mpr forward.2.1,
        ConnectedComponent.connectedComponentMk_eq_of_adj (G := oppositeRowCohortGraph rows i)
          ⟨j,Or.inl ⟨forward,backward⟩⟩⟩)
  obtain ⟨sizes,pieces,pieceSimple,⟨pieceFree,pieceUnique⟩,width,mass,_,remainder⟩ :=
    split_of_profiled_capped_path_partitions simple links pools
      (fun _ pieces => HalfBridgeFree (Before pieces) 5 ∧ UniqueOppositePartnersAtVertices pieces)
      (fun sizes pieces pieceSimple _ _ covers steps apart together => by
        have parentMono : Monotone (fun (i : Σₗ i : Fin p, Fin (sizes i)) => i.fst) := by
          intro i j h
          rcases Sigma.Lex.le_def.mp h with hlt | ⟨eq,_⟩
          · exact hlt.le
          · exact eq.le
        have aligned : AlignedOppositePieces rows pieces (fun i => i.fst) := by
          intro i j x y forward backward
          have same {r x y} (xy : Before rows r x y) (reverse : links r x y) :
              ∃ a, a.fst = r ∧ x ∈ pieces a ∧ y ∈ pieces a := by
            obtain ⟨a,ha,xIn⟩ := covers xy.1
            obtain ⟨b,hb,yIn⟩ := covers xy.2.1
            have eq := together (ha.trans hb.symm) xIn yIn (ha.symm ▸ reverse)
            exact ⟨a,ha,xIn,eq.symm ▸ yIn⟩
          exact ⟨fun _ => by simpa only [and_left_comm,and_comm] using same backward ⟨i,backward,forward⟩,
            fun _ => same forward ⟨j,forward,backward⟩⟩
        exact ⟨halfFive_of_alignedOppositePieces free pieceSimple parentMono
          (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d) aligned,
          uniqueOppositePartnersAtVertices_of_disjoint_pieces unique
            (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d)⟩)
  exact ⟨sizes,pieces,pieceSimple,pieceFree,pieceUnique,width,mass,remainder⟩

private theorem densePackedCohortCapacity {q M w : ℕ} (positive : 0 < q)
    (fits : w ≤ 4*M/q) :
    4*M < (4*M/q-w+1)*q+w*q := by
  let width := 4*M/q
  have rounding := four_average_width_product positive (M := M)
  change 4*M < width*q+q at rounding
  have same : width-w+1+w = width+1 := by change w ≤ width at fits; omega
  calc
    _ < width*q+q := rounding
    _ = (width+1)*q := by ring
    _ = (width-w+1)*q+w*q := by rw [← Nat.add_mul,same]

private theorem packed_both_cohorts_margin {M K R a b : ℕ} (positive : 0 < M)
    (lower : 6*M ≤ 11*K) (upper : K ≤ M) (captured : K ≤ R+(a+b))
    (vertex : 15*M*a ≤ K^2) (path : 27*M*b ≤ 2*K^2) :
    (1000+2)*M ≤ 2*1000*R := by
  have lo : 6*(M:ℝ) ≤ 11*(K:ℝ) := by exact_mod_cast lower
  have hi : (K:ℝ) ≤ (M:ℝ) := by exact_mod_cast upper
  have paidV : 15*(M:ℝ)*(a:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast vertex
  have paidP : 27*(M:ℝ)*(b:ℝ) ≤ 2*(K:ℝ)^2 := by exact_mod_cast path
  have kept : (K:ℝ) ≤ (R:ℝ)+((a:ℝ)+(b:ℝ)) := by exact_mod_cast captured
  have comparison := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 1371*(M:ℝ)-209*(K:ℝ) by
    linarith only [hi,Nat.cast_nonneg (α := ℝ) M])
  have scaled := mul_le_mul_of_nonneg_left kept (show 0 ≤ 135*(M:ℝ) by positivity)
  have margin : (135*(M:ℝ))*((1002/2000 : ℝ)*(M:ℝ)) ≤ (135*(M:ℝ))*(R:ℝ) := by
    nlinarith only [comparison,paidV,paidP,scaled,sq_nonneg (M:ℝ)]
  have cancelled := le_of_mul_le_mul_left margin (show 0 < 135*(M:ℝ) by positivity)
  exact_mod_cast (show (1002:ℝ)*(M:ℝ) ≤ 2000*(R:ℝ) by linarith only [cancelled])

/-- As long as the remaining opposite cohorts have size at most five,
the two nearly full bin profiles suffice with six elevenths of the mass. -/
theorem regularization_list_frozen_half_five_of_dense_bounded_cohorts {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (denseVertices : 8*n ≤ M) (denseRows : 8*p ≤ M)
    (lower : 6*M ≤ 11*(∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M)
    (bounded : ∀ ⦃i j x⦄, OppositeAtVertex rows x i j →
      ((rows i).toFinset ∩ (rows j).toFinset).card ≤ 5) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let L := 4*M/p
  let D := 4*M/n
  have nFit : n ≤ M := by omega
  have pFit : p ≤ M := by omega
  have Lwide : 5 ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  obtain ⟨sizes,pieces,pieceSimple,pieceFree,pieceUnique,width,mass,remainder⟩ :=
    split_half_five_of_bounded_partner_cohorts rows simple free unique (by decide) Lwide bounded
  let J := Σₗ i : Fin p, Fin (sizes i)
  let fullI : Finset J := univ.filter fun i => L-5+1 ≤ (pieces i).length
  have restI : (univ \ fullI).card ≤ p := by
    have same : univ \ fullI = univ.filter (fun i => (pieces i).length < L-5+1) := by
      ext i
      simp [fullI]
    rwa [same]
  have vertexCapacity := densePackedCohortCapacity (M := M) hn (w := 2) Dwide
  have pathCapacity := densePackedCohortCapacity (M := M) hp (w := 5) Lwide
  change 4*M < (D-2+1)*n+2*n at vertexCapacity
  change 4*M < (L-5+1)*p+5*p at pathCapacity
  have capacityV : 15*M ≤ 4*((D-1)*n) := by
    rw [show D-1 = D-2+1 by omega]
    omega
  have capacityI : 27*M ≤ 8*((L-5+1)*p) := by omega
  have pieceUpper := mass.trans_le upper
  refine regularization_list_frozen_half_five_of_packed_vertex_and_row_profile (threshold := L-5+1) pieces pieceSimple pieceFree
    pieceUnique hn hp nFit pFit Dwide (show 0 < L-5+1 by omega) pieceUpper width fullI
    (fun i on => (mem_filter.mp on).2) restI (pieceUpper.trans (show M ≤ (D-1)*n by omega)) (pieceUpper.trans (show M ≤ (L-5+1)*p by omega)) ?_
  dsimp only
  intro R a b captured lostV lostP
  have vertex : 15*M*a ≤ (∑ i : J, (pieces i).length)^2 :=
    (Nat.mul_le_mul_right a capacityV).trans lostV
  have path : 27*M*b ≤ 2*(∑ i : J, (pieces i).length)^2 := calc
    _ ≤ (8*((L-5+1)*p))*b := Nat.mul_le_mul_right b capacityI
    _ = 2*(4*((L-5+1)*p)*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 lostP
  rw [mass] at captured vertex path
  exact packed_both_cohorts_margin (hn.trans_le nFit) lower upper captured vertex path

/-- The original-average half-five bounds hold when each opposite row pair
has at most five common labels. This needs no prepared opposite matching. -/
theorem regularization_list_frozen_half_five_of_opposite_overlaps_le_five {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 5) :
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
  · have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
    obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_of_bounded_opposite_pairs
      rows simple freeThree 4 bounded
    have nRoom : 8*n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    have pRoom : 8*p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
    refine regularization_list_frozen_half_five_of_dense_bounded_cohorts kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hn hp nRoom pRoom mass (sum_le_sum fun i _ => (sub i).length_le) ?_
    intro i j x pair
    have step {j x y} (before : Before kept j x y) : Before rows j x y :=
      listBefore_of_sublist (simple j) (sub j) before
    have lift : OppositeAtVertex rows x i j := by
      obtain ⟨y,⟨forward,backward⟩ | ⟨forward,backward⟩⟩ := pair
      · exact ⟨y,Or.inl ⟨step forward,step backward⟩⟩
      · exact ⟨y,Or.inr ⟨step forward,step backward⟩⟩
    have contained : (kept i).toFinset ∩ (kept j).toFinset ⊆ (rows i).toFinset ∩ (rows j).toFinset := by
      intro a on
      obtain ⟨left,right⟩ := mem_inter.mp on
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp left)),
        List.mem_toFinset.mpr ((sub j).subset (List.mem_toFinset.mp right))⟩
    apply (card_le_card contained).trans
    rcases lt_or_gt_of_ne lift.ne_rows with earlier | later
    · exact bounded (i,j) (mem_orderedOppositePairs.mpr ⟨x,earlier,lift⟩)
    · simpa only [inter_comm] using bounded (j,i) (mem_orderedOppositePairs.mpr ⟨x,later,lift.symm⟩)

/-- The five-label overlap criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_opposite_overlaps_le_five {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 5) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 1000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 1000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_opposite_overlaps_le_five rows
        (fun i => (valid i).2) free hn hp dense long bounded)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

end OnlineReachabilityPreservers
