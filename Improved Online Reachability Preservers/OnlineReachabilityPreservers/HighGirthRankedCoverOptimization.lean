import OnlineReachabilityPreservers.HighGirthProjectedTerminalRepair

/-! Choose a joint cover by the certified mass after rank projection. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem HalfSixJointIncidenceCover.mono {n p : ℕ} {paths : Fin p → List (Fin n)}
    {deleted further : Finset (Fin p × Fin n)} (cover : HalfSixJointIncidenceCover paths deleted)
    (sub : deleted⊆further) : HalfSixJointIncidenceCover paths further := by
  have bridgeAvoid {k : ℕ} {b : Bridge (SourceAudit.BeforeIn paths) k}
      (kept : b.AvoidsDeletedIncidences further) : b.AvoidsDeletedIncidences deleted :=
    ⟨⟨fun member => kept.1.1 (sub member),fun member => kept.1.2 (sub member)⟩,
      fun i => ⟨fun member => (kept.2 i).1 (sub member),fun member => (kept.2 i).2 (sub member)⟩⟩
  have cycleAvoid {c : DirectedRowTriangle paths}
      (kept : c.AvoidsDeletedIncidences further) : c.AvoidsDeletedIncidences deleted :=
    fun i => ⟨fun member => (kept i).1 (sub member),fun member => (kept i).2 (sub member)⟩
  refine ⟨?_,?_,?_⟩
  · intro edge on
    obtain ⟨ip,member⟩ := cover.1 edge on
    obtain ⟨inEdge,inOld⟩ := mem_inter.mp member
    exact ⟨ip,mem_inter.mpr ⟨inEdge,sub inOld⟩⟩
  · intro v pattern backwards causes
    exact cover.2.1 v pattern backwards ⟨bridgeAvoid causes.1,cycleAvoid causes.2⟩
  · intro b c j interval causes
    exact cover.2.2 b c j interval ⟨bridgeAvoid causes.1,cycleAvoid causes.2⟩

theorem proportional_fiber_charge_mono_copies {a b d : ℕ} (aPos : 0<a) (ordered : a≤b) :
    ((a-1)*d)/a≤((b-1)*d)/b := by
  apply (Nat.le_div_iff_mul_le (aPos.trans_le ordered)).mpr
  refine Nat.le_of_mul_le_mul_right ?_ aPos
  calc
    _ = (((a-1)*d)/a*a)*b := by ring
    _ ≤ ((a-1)*d)*b := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = a*b*d-b*d := by
      simp only [Nat.sub_mul,one_mul]
      rw [show a*d*b=a*b*d by ring, Nat.mul_comm d b]
    _ ≤ a*b*d-a*d := Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ordered) _
    _ = ((b-1)*d)*a := by
      simp only [Nat.sub_mul,one_mul]
      rw [show b*d*a=a*b*d by ring, Nat.mul_comm d a]

theorem projectSectionLossCharge_mono_copies {V : Type*} [Fintype V]
    (lower upper degree : V → ℕ) (positive : ∀ v, 0<lower v) (fit : ∀ v, lower v≤upper v) :
    projectSectionLossCharge lower degree≤projectSectionLossCharge upper degree :=
  sum_le_sum (fun v _ => proportional_fiber_charge_mono_copies (positive v) (fit v))

private theorem erasePieceIncidences_sublist_of_mask_subset {I V : Type*} [DecidableEq V]
    (paths : I → List V) {small large : Finset (I × V)} (maskSub : small⊆large) (i : I) :
    (erasePieceIncidences paths large i).Sublist (erasePieceIncidences paths small i) := by
  classical
  unfold erasePieceIncidences
  let survives (v : V) := decide ((i,v)∉large)
  have same : (paths i).filter survives=((paths i).filter (fun v => decide ((i,v)∉small))).filter survives := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases present : (i,v)∈large
    · simp [survives,present]
    · have notSmall : (i,v)∉small := fun on => present (maskSub on)
      simp [survives,present,notSmall]
  rw [same]
  exact List.filter_sublist

/-- A larger mask can only reduce the surviving-degree projection
charge, since it reduces both degrees and required copy counts. -/
theorem rankedSectionRetainedLossCharge_anti_mask {n t u m : ℕ}
    (template : Fin t → List (Fin u)) {small large : Finset (Fin t × Fin u)}
    (embed : Fin n → Fin u ↪ Fin m) (simple : ∀ i, (template i).Nodup) (maskSub : small⊆large) :
    rankedSectionRetainedLossCharge template large embed≤rankedSectionRetainedLossCharge template small embed := by
  let smaller := erasePieceIncidences template large
  let larger := erasePieceIncidences template small
  let copiesSmall := terminalRefinementCopiesAt smaller embed
  let copiesLarge := terminalRefinementCopiesAt larger embed
  let degreeSmall (v : Fin m) :=
    (occurrences (fun i => (supportTemplateRows smaller embed i).toFinset) v).card
  let degreeLarge (v : Fin m) :=
    (occurrences (fun i => (supportTemplateRows larger embed i).toFinset) v).card
  have sub (i) : (smaller i).Sublist (larger i) :=
    erasePieceIncidences_sublist_of_mask_subset template maskSub i
  have compareCopies (v) : copiesSmall v≤copiesLarge v :=
    terminalRefinementCopiesAt_le_of_sublist smaller larger embed
      (fun i => (erasePieceIncidences_sublist template small i).nodup (simple i)) sub v
  have compareDegrees (v) : degreeSmall v≤degreeLarge v := by
    apply card_le_card
    intro i present
    simp only [mem_occurrences,List.mem_toFinset] at present ⊢
    let pair := finProdFinEquiv.symm i
    exact ((sub pair.2).map (embed pair.1)).subset present
  exact (projectSectionLossCharge_mono_copies copiesSmall copiesLarge degreeSmall
    (terminalRefinementCopiesAt_pos smaller embed) compareCopies).trans
      (projectSectionLossCharge_mono_degrees copiesLarge degreeSmall degreeLarge compareDegrees)

/-- Removing every actual incidence hits every rectangle and every
terminal or interval conflict. -/
theorem halfSixJointIncidenceCover_all_incidences {n p : ℕ} (paths : Fin p → List (Fin n)) :
    HalfSixJointIncidenceCover paths (pieceIncidences paths univ) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro edge on
    have sub := commonVertexPairRectangles_support paths edge on
    obtain ⟨pair,_,placement⟩ := mem_biUnion.mp on
    obtain ⟨vertices,vOn,eq⟩ := mem_image.mp placement
    have two := (mem_powersetCard.mp vOn).2
    obtain ⟨v,member⟩ := card_pos.mp (by rw [two]; decide)
    have present : (pair.1,v)∈edge := by
      rw [← eq]
      exact mem_product.mpr ⟨mem_insert_self _ _,member⟩
    exact ⟨_,mem_inter.mpr ⟨present,sub present⟩⟩
  · intro _ pattern _ survives
    exact survives.1.1.1 (mem_pieceIncidences.mpr ⟨mem_univ _,pattern.triangle.riverStep.1⟩)
  · intro bridge _ _ _ survives
    exact survives.1.1.1 (mem_pieceIncidences.mpr ⟨mem_univ _,bridge.riverStep.1⟩)

private theorem erasePieceIncidences_inter_pieceIncidences {n p : ℕ}
    (paths : Fin p → List (Fin n)) (mask : Finset (Fin p × Fin n)) :
    erasePieceIncidences paths (mask ∩ pieceIncidences paths univ)=erasePieceIncidences paths mask := by
  classical
  funext i
  unfold erasePieceIncidences
  apply List.filter_congr
  intro v present
  have cell : (i,v)∈pieceIncidences paths univ := mem_pieceIncidences.mpr ⟨mem_univ _,present⟩
  simp [cell]

/-- Unsupported mask entries affect neither erasure nor cover validity. -/
theorem HalfSixJointIncidenceCover.restrict_support {n p : ℕ} {paths : Fin p → List (Fin n)}
    {mask : Finset (Fin p × Fin n)} (cover : HalfSixJointIncidenceCover paths mask)
    (simple : ∀ i, (paths i).Nodup) : HalfSixJointIncidenceCover paths (mask ∩ pieceIncidences paths univ) := by
  classical
  refine ⟨?_,?_⟩
  · intro edge on
    obtain ⟨cell,member⟩ := cover.1 edge on
    obtain ⟨onEdge,onMask⟩ := mem_inter.mp member
    exact ⟨cell,mem_inter.mpr ⟨onEdge,mem_inter.mpr ⟨onMask,commonVertexPairRectangles_support paths edge on onEdge⟩⟩⟩
  · apply (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple _).mpr
    rw [erasePieceIncidences_inter_pieceIncidences]
    exact (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple _).mp cover.2

/-- A certified floor accounts for both the surviving mass after erasure
and the cost of identifying the refined copies. -/
noncomputable def rankedSectionCertifiedMass {n t u m : ℕ} (template : Fin t → List (Fin u))
    (mask : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) : ℕ :=
  n*(∑ i, (erasePieceIncidences template mask i).length)-rankedSectionRetainedLossCharge template mask embed

private theorem exists_supported_mask_max_of_invariant {A : Type*} [DecidableEq A]
    (support : Finset A) (valid : Finset A → Prop) (score : Finset A → ℕ)
    (fullValid : valid support) (restrict : ∀ mask, valid mask → valid (mask ∩ support))
    (invariant : ∀ mask, score (mask ∩ support)=score mask) :
    ∃ mask⊆support, valid mask ∧ ∀ other, valid other → score other≤score mask := by
  classical
  let options := support.powerset.filter valid
  have present : support∈options := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),fullValid⟩
  obtain ⟨mask,on,maximal⟩ := exists_max_image options score ⟨support,present⟩
  obtain ⟨inPower,good⟩ := mem_filter.mp on
  refine ⟨mask,mem_powerset.mp inPower,good,?_⟩
  intro other allowed
  have clipped : other ∩ support∈options :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,restrict other allowed⟩
  exact (invariant other) ▸ maximal _ clipped

private theorem exists_jointCover_max_of_support_invariant {t u : ℕ}
    (template : Fin t → List (Fin u)) (simple : ∀ i, (template i).Nodup)
    (score : Finset (Fin t × Fin u) → ℕ)
    (invariant : ∀ mask, score (mask ∩ pieceIncidences template univ)=score mask) :
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∀ other, HalfSixJointIncidenceCover template other → score other≤score mask :=
  exists_supported_mask_max_of_invariant (pieceIncidences template univ)
    (HalfSixJointIncidenceCover template) score (halfSixJointIncidenceCover_all_incidences template)
    (fun _ valid => valid.restrict_support simple) invariant

/-- A supported joint cover attains the largest certified floor among all
joint covers. -/
theorem exists_rankedSection_max_certified_mass {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (simple : ∀ i, (template i).Nodup) :
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∀ other, HalfSixJointIncidenceCover template other →
        rankedSectionCertifiedMass template other embed≤rankedSectionCertifiedMass template mask embed := by
  apply exists_jointCover_max_of_support_invariant template simple
  intro mask
  unfold rankedSectionCertifiedMass rankedSectionRetainedLossCharge
  rw [erasePieceIncidences_inter_pieceIncidences]

/-- The maximum certified mass is a lower bound for a single safe
projection of a supported joint cover inside the original budgets. -/
theorem exists_halfSix_ranked_section_repair_with_optimal_certificate {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (supports : Fin n → List (Fin m)) (simple : ∀ i, (template i).Nodup)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let paths := supportTemplateRows template embed
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∃ repaired : Fin (n*t) → List (Fin m),
        (∀ i, (repaired i).Sublist (paths i)) ∧
        (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
          y∈repaired i → y∈repaired j → x=y) ∧
        HalfSixIntervalTrianglesSafe repaired ∧
        rankedSectionCertifiedMass template mask embed≤∑ i, (repaired i).length ∧
        (∀ other, HalfSixJointIncidenceCover template other →
          rankedSectionCertifiedMass template other embed≤rankedSectionCertifiedMass template mask embed) := by
  obtain ⟨mask,supported,cover,optimal⟩ := exists_rankedSection_max_certified_mass template embed simple
  obtain ⟨repaired,sub,unique,safe,_,_,charge,_⟩ :=
    exists_halfSix_ranked_section_repair_with_retained_loss template mask embed supports simple cover covered girth
  exact ⟨mask,supported,cover,repaired,sub,unique,safe,Nat.sub_le_iff_le_add.mpr charge,optimal⟩

/-- The exact maximum mass of a safe ranked section over all joint
covers is attained by a supported cover. -/
theorem exists_halfSix_ranked_section_repair_with_maximum_mass {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (supports : Fin n → List (Fin m)) (simple : ∀ i, (template i).Nodup)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let paths := supportTemplateRows template embed
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∃ repaired : Fin (n*t) → List (Fin m),
        (∀ i, (repaired i).Sublist (paths i)) ∧
        (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
          y∈repaired i → y∈repaired j → x=y) ∧
        HalfSixIntervalTrianglesSafe repaired ∧
        (∑ i, (repaired i).length)=rankedSectionProjectionMass template mask embed ∧
        (∀ other, HalfSixJointIncidenceCover template other →
          rankedSectionProjectionMass template other embed≤∑ i, (repaired i).length) ∧
        let kept := erasePieceIncidences template mask
        ∃ select : Fin m → Fin (terminalRefinementVertexBudget kept embed),
          Function.RightInverse select (rankedTerminalProjection kept embed) ∧
          repaired=projectSectionRows (supportTemplateRows kept (rankedTerminalEmbedding kept embed))
            (rankedTerminalProjection kept embed) select := by
  have invariant (mask : Finset (Fin t × Fin u)) :
      rankedSectionProjectionMass template (mask ∩ pieceIncidences template univ) embed=
        rankedSectionProjectionMass template mask embed := by
    unfold rankedSectionProjectionMass
    rw [erasePieceIncidences_inter_pieceIncidences]
  obtain ⟨mask,supported,cover,optimal⟩ := exists_jointCover_max_of_support_invariant template simple
    (fun mask => rankedSectionProjectionMass template mask embed) invariant
  obtain ⟨repaired,sub,unique,safe,mass,_,_,_,_,sectionWitness⟩ :=
    exists_halfSix_ranked_section_repair_attaining_projection_mass
      template mask embed supports simple cover covered girth
  exact ⟨mask,supported,cover,repaired,sub,unique,safe,mass,
    fun other valid => (optimal other valid).trans_eq mass.symm,sectionWitness⟩

/-- Masks that erase any incidence pay at least one incidence per copy.
Masks with no supported entry give the same score as the empty mask. -/
theorem rankedSectionProjectionMass_le_max_empty_and_one_deletion {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (mask : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (simple : ∀ i, (template i).Nodup) :
    rankedSectionProjectionMass template mask embed≤
      max (rankedSectionProjectionMass template ∅ embed) (n*((∑ i, (template i).length)-1)) := by
  classical
  let support := pieceIncidences template univ
  by_cases none : mask ∩ support=∅
  · have same : erasePieceIncidences template mask=erasePieceIncidences template ∅ := by
      rw [← erasePieceIncidences_inter_pieceIncidences,show mask ∩ support=∅ from none]
    have unchanged : rankedSectionProjectionMass template mask embed=
        rankedSectionProjectionMass template ∅ embed := by
      unfold rankedSectionProjectionMass
      rw [same]
    rw [unchanged]
    exact le_max_left _ _
  · have removed : 0<(mask ∩ support).card := card_pos.mpr (nonempty_iff_ne_empty.mpr none)
    have balance := erasePieceIncidences_mass_add_loss simple univ mask
    rw [inter_comm] at balance
    change (∑ i, (erasePieceIncidences template mask i).length)+(mask ∩ support).card=
      ∑ i, (template i).length at balance
    have remaining : (∑ i, (erasePieceIncidences template mask i).length)≤
        (∑ i, (template i).length)-1 := by omega
    exact (rankedSectionProjectionMass_le_kept_mass template mask embed simple).trans
      ((Nat.mul_le_mul_left n remaining).trans (le_max_right _ _))

/-- Local tests on retained rows, with their actual arrival order. -/
def OwnerLocalIntervalRepair {I J V : Type*} [LinearOrder I] [DecidableEq V]
    (rows : I → List V) (owner : I → J) : Prop :=
  (∀ ⦃i j x y⦄, owner i=owner j → i≠j →
    x∈rows i → x∈rows j → y∈rows i → y∈rows j → x=y) ∧
  ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : I // owner i=g} => rows i.val)

private theorem exists_ownerLocalRepair_max_of_rows_score {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s) (score : (Fin p → List (Fin n)) → ℕ) :
    ∃ mask⊆pieceIncidences paths univ, OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner ∧
      ∀ other, OwnerLocalIntervalRepair (erasePieceIncidences paths other) owner →
        score (erasePieceIncidences paths other)≤score (erasePieceIncidences paths mask) := by
  classical
  let support := pieceIncidences paths univ
  have emptyRows : erasePieceIncidences paths support=fun _ => [] := by
    funext i
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v on
    obtain ⟨present,allowed⟩ := mem_erasePieceIncidences.mp on
    exact allowed (mem_pieceIncidences.mpr ⟨mem_univ _,present⟩)
  have passes : OwnerLocalIntervalRepair (erasePieceIncidences paths support) owner := by
    rw [emptyRows]
    refine ⟨fun {_ _ _ _} _ _ present => (List.not_mem_nil present).elim,fun _ => ⟨?_,?_⟩⟩
    · intro v pattern
      exact (List.not_mem_nil pattern.outStep.1).elim
    · intro bridge _ _ _
      exact (List.not_mem_nil bridge.riverStep.1).elim
  apply exists_supported_mask_max_of_invariant support
    (fun mask => OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (fun mask => score (erasePieceIncidences paths mask)) passes
  · intro mask allowed
    rw [erasePieceIncidences_inter_pieceIncidences]
    exact allowed
  · intro mask
    rw [erasePieceIncidences_inter_pieceIncidences]

/-- The ranked incidence score for a mask that can vary by row.
On simple rows it equals the best mass among projection sections. -/
noncomputable def ownerRankedProjectionMass {n p s : ℕ} (paths : Fin p → List (Fin n))
    (mask : Finset (Fin p × Fin n)) (owner : Fin p → Fin s) : ℕ :=
  let kept := erasePieceIncidences paths mask
  projectSectionMaximumMass (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i))) Sigma.fst

/-- There is a supported mask attaining the highest ranked incidence
score among all masks satisfying the local tests. -/
theorem exists_ownerRankedProjectionMass_maximum {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s) :
    ∃ mask⊆pieceIncidences paths univ, OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner ∧
      ∀ other, OwnerLocalIntervalRepair (erasePieceIncidences paths other) owner →
        ownerRankedProjectionMass paths other owner≤ownerRankedProjectionMass paths mask owner := by
  exact exists_ownerLocalRepair_max_of_rows_score paths owner (fun rows =>
    projectSectionMaximumMass (fun i => (rows i).map (ownerRankedEmbedding rows owner (owner i))) Sigma.fst)

/-- For owner-ordered high-girth supports, one supported mask and one
section attain the global maximum over locally valid masks within the
original row and vertex label budgets. -/
theorem exists_ownerRankedSection_repair_with_maximum_mass {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s) (ordered : Monotone owner)
    (supports : Fin s → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    ∃ mask⊆pieceIncidences paths univ,
      let kept := erasePieceIncidences paths mask
      OwnerLocalIntervalRepair kept owner ∧
      ∃ select : Fin n → OwnerRefinedVertex kept owner, Function.RightInverse select Sigma.fst ∧
        let clean := projectSectionRows (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i)))
          Sigma.fst select
        (∀ i, (clean i).Sublist (paths i)) ∧
        (∀ ⦃i j x y⦄, i≠j → x∈clean i → x∈clean j → y∈clean i → y∈clean j → x=y) ∧
        HalfSixIntervalTrianglesSafe clean ∧
        (∑ i, (clean i).length)=ownerRankedProjectionMass paths mask owner ∧
        (∀ other, OwnerLocalIntervalRepair (erasePieceIncidences paths other) owner →
          ownerRankedProjectionMass paths other owner≤∑ i, (clean i).length) := by
  obtain ⟨mask,support,valid,maximal⟩ := exists_ownerRankedProjectionMass_maximum paths owner
  obtain ⟨select,inverse,sub,unique,safe,mass⟩ := exists_ownerRankedSection_repair_attaining_maximum
    paths (erasePieceIncidences paths mask) owner ordered supports simple (erasePieceIncidences_sublist paths mask)
    (fun {_ _} => on) girth (fun {i j x y} => @valid.1 i j x y) valid.2
  exact ⟨mask,support,valid,select,inverse,sub,unique,safe,mass,
    fun other allowed => (maximal other allowed).trans_eq mass.symm⟩


/-- A sublist of a simple row is determined by its membership set. -/
private theorem filter_mem_eq_of_nodup_sublist {V : Type*} [DecidableEq V]
    {kept raw : List V} (sub : kept.Sublist raw) (simple : raw.Nodup) :
    raw.filter (fun v => decide (v∈kept))=kept := by
  induction sub with
  | slnil => rfl
  | @cons tail raw a sub ih =>
    obtain ⟨notOn,simpleTail⟩ := List.nodup_cons.mp simple
    have notKept : a∉tail := fun on => notOn (sub.subset on)
    simp [notKept,ih simpleTail]
  | @cons_cons tail raw a sub ih =>
    obtain ⟨notOn,simpleTail⟩ := List.nodup_cons.mp simple
    have eq : raw.filter (fun v => decide (v∈a::tail))=raw.filter (fun v => decide (v∈tail)) := by
      apply List.filter_congr
      intro v on
      have ne : v≠a := fun h => notOn (h ▸ on)
      simp [ne]
    have chosen : decide (a∈a::tail)=true := decide_eq_true List.mem_cons_self
    rw [List.filter_cons,chosen]
    change a :: raw.filter (fun v => decide (v∈a::tail))=a::tail
    rw [eq,ih simpleTail]

/-- Any rowwise sublist family of a simple input is realized by a
supported incidence mask. -/
theorem exists_supported_erasePieceIncidences_eq_of_sublist {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (kept i).Sublist (paths i)) :
    ∃ mask⊆pieceIncidences paths univ, erasePieceIncidences paths mask=kept := by
  let mask := pieceIncidences paths univ \ pieceIncidences kept univ
  refine ⟨mask,sdiff_subset,?_⟩
  funext i
  have erasure : erasePieceIncidences paths mask i=(paths i).filter (fun v => decide (v∈kept i)) := by
    unfold erasePieceIncidences
    apply List.filter_congr
    intro v on
    have atPath : (i,v)∈pieceIncidences paths univ := mem_pieceIncidences.mpr ⟨mem_univ _,on⟩
    simp [mask,mem_sdiff,atPath,mem_pieceIncidences]
  rw [erasure,filter_mem_eq_of_nodup_sublist (sub i) (simple i)]

/-- If the retained rows already pass the global interval test, the
ranked projection retains them in full. -/
theorem ownerRankedProjectionMass_eq_kept_mass_of_erase_safe {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (mask : Finset (Fin p × Fin n)) (owner : Fin p → Fin s)
    (ordered : Monotone owner) (supports : Fin s → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (safe : HalfSixIntervalTrianglesSafe (erasePieceIncidences paths mask)) :
    ownerRankedProjectionMass paths mask owner=(∑ i, (erasePieceIncidences paths mask i).length) := by
  classical
  let kept := erasePieceIncidences paths mask
  let refined (i : Fin p) := (kept i).map (ownerRankedEmbedding kept owner (owner i))
  have owners := (crossOwnerTerminalArrivals_iff_local_roles kept owner ordered supports
    (fun {_ _} h => on (mem_erasePieceIncidences.mp h).1) girth).mp
      (fun v pattern _ => safe.1 v pattern)
  have one (v : Fin n) : ownerRefinementCopiesAt kept owner v=1 := by
    unfold ownerRefinementCopiesAt terminalOwnerCopies
    split
    · rename_i conflict
      obtain ⟨g,h,earlier,⟨cycle,reversed,root⟩,bridge,terminal⟩ := conflict
      exact (reversed.not_ge (owners earlier bridge cycle (terminal.trans root.symm))).elim
    · rfl
  let select (v : Fin n) : OwnerRefinedVertex kept owner :=
    ⟨v,⟨0,by rw [one]; decide⟩⟩
  have left (w : OwnerRefinedVertex kept owner) : select w.fst=w := by
    rcases w with ⟨v,rank⟩
    change (⟨v,⟨0,_⟩⟩ : OwnerRefinedVertex kept owner)=⟨v,rank⟩
    apply congrArg (Sigma.mk v)
    apply Fin.ext
    have bound : rank.val < 1 := rank.isLt.trans_le (one v).le
    exact (Nat.lt_one_iff.mp bound).symm
  have same (i : Fin p) : projectSectionRows refined Sigma.fst select i=kept i := by
    unfold projectSectionRows
    simp only [left,decide_true,List.filter_true,refined,List.map_map]
    change (kept i).map id=kept i
    simp
  have nodup (i : Fin p) : (refined i).Nodup :=
    ((erasePieceIncidences_sublist paths mask i).nodup (simple i)).map
      (ownerRankedEmbedding kept owner (owner i)).injective
  obtain ⟨chosen,inverse,mass⟩ := exists_projectSectionRows_attaining_maximum
    refined nodup Sigma.fst (ownerRankedProjection_surjective kept owner)
  have selected : chosen=select := by
    funext v
    exact (left (chosen v)).symm.trans (congrArg select (inverse v))
  rw [selected] at mass
  simpa only [same,ownerRankedProjectionMass] using mass.symm

private theorem global_joint_optimum_of_local_section {n p s : ℕ}
    (paths clean : Fin p → List (Fin n)) (owner : Fin p → Fin s)
    (supports : Fin s → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (sub : ∀ i, (clean i).Sublist (paths i))
    (unique : ∀ ⦃i j x y⦄, i≠j → x∈clean i → x∈clean j → y∈clean i → y∈clean j → x=y)
    (safe : HalfSixIntervalTrianglesSafe clean)
    (score : Finset (Fin p × Fin n) → ℕ)
    (maximal : ∀ other, OwnerLocalIntervalRepair (erasePieceIncidences paths other) owner →
      score other≤∑ i, (clean i).length)
    (noLoss : ∀ other, HalfSixIntervalTrianglesSafe (erasePieceIncidences paths other) →
      score other=∑ i, (erasePieceIncidences paths other i).length) :
    ∃ deleted⊆pieceIncidences paths univ, HalfSixJointIncidenceCover paths deleted ∧
      erasePieceIncidences paths deleted=clean ∧
      ∀ other, HalfSixJointIncidenceCover paths other →
        (∑ i, (erasePieceIncidences paths other i).length)≤∑ i, (erasePieceIncidences paths deleted i).length := by
  obtain ⟨deleted,contained,same⟩ := exists_supported_erasePieceIncidences_eq_of_sublist paths clean simple sub
  have valid : HalfSixJointIncidenceCover paths deleted := by
    have iff := halfSixJointIncidenceCover_iff_erased_properties paths simple deleted
    exact iff.mpr (same.symm ▸ ⟨fun {i j x y} => @unique i j x y,safe⟩)
  refine ⟨deleted,contained,valid,same,?_⟩
  intro other globallyValid
  have shared := (halfSixJointIncidenceCover_iff_erased_owner_properties paths simple other owner supports
    (fun {_ _} => on) girth).mp globallyValid
  have localValid : OwnerLocalIntervalRepair (erasePieceIncidences paths other) owner := by
    refine ⟨?_,fun g => (shared.1 g).2⟩
    intro i j x y g different xi xj yi yj
    exact @(shared.1 (owner j)).1 ⟨i,g⟩ ⟨j,rfl⟩ x y
      (fun eq => different (congrArg Subtype.val eq)) xi xj yi yj
  have safeOther := (halfSixJointIncidenceCover_erased_properties paths simple other globallyValid).2
  rw [same]
  exact (noLoss other safeOther).symm.le.trans (maximal other localValid)

/-- The mask and section optimization also realizes the maximum among
all globally safe supported incidence erasures on the original labels. -/
theorem exists_ownerRankedProjection_global_joint_optimum {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s) (ordered : Monotone owner)
    (supports : Fin s → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    ∃ deleted⊆pieceIncidences paths univ, HalfSixJointIncidenceCover paths deleted ∧
      (∀ other, HalfSixJointIncidenceCover paths other →
        (∑ i, (erasePieceIncidences paths other i).length)≤∑ i, (erasePieceIncidences paths deleted i).length) ∧
      ∃ mask⊆pieceIncidences paths univ,
        let kept := erasePieceIncidences paths mask
        OwnerLocalIntervalRepair kept owner ∧
        ∃ select : Fin n → OwnerRefinedVertex kept owner, Function.RightInverse select Sigma.fst ∧
          erasePieceIncidences paths deleted=
            projectSectionRows (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i))) Sigma.fst select ∧
          (∑ i, (erasePieceIncidences paths deleted i).length)=ownerRankedProjectionMass paths mask owner ∧
          (∀ mask', OwnerLocalIntervalRepair (erasePieceIncidences paths mask') owner →
            ownerRankedProjectionMass paths mask' owner≤∑ i, (erasePieceIncidences paths deleted i).length) := by
  obtain ⟨mask,supported,localPass,select,inverse,sub,unique,safe,mass,maximal⟩ :=
    exists_ownerRankedSection_repair_with_maximum_mass paths owner ordered supports simple (fun {_ _} => on) girth
  let kept := erasePieceIncidences paths mask
  let clean := projectSectionRows (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i))) Sigma.fst select
  obtain ⟨deleted,contained,valid,same,optimal⟩ := global_joint_optimum_of_local_section
    paths clean owner supports simple (fun {_ _} => on) girth sub (fun {i j x y} => @unique i j x y)
    safe (fun other => ownerRankedProjectionMass paths other owner) maximal (fun other safeOther =>
      ownerRankedProjectionMass_eq_kept_mass_of_erase_safe paths other owner ordered supports
        simple (fun {_ _} => on) girth safeOther)
  refine ⟨deleted,contained,valid,optimal,mask,supported,localPass,select,inverse,same,?_,?_⟩
  · rw [same]
    exact mass
  · intro other pass
    rw [same]
    exact maximal other pass


/-- Among all joint covers, including ones listing unsupported entries,
the optimal mask minimizes the number of original incidences erased. -/
theorem exists_supported_halfSixJointIncidenceCover_min_erasure {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s) (ordered : Monotone owner)
    (supports : Fin s → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    ∃ deleted⊆pieceIncidences paths univ, HalfSixJointIncidenceCover paths deleted ∧
      ∀ other, HalfSixJointIncidenceCover paths other →
        deleted.card≤(pieceIncidences paths univ∩other).card := by
  obtain ⟨deleted,contained,valid,optimal,_⟩ := exists_ownerRankedProjection_global_joint_optimum
    paths owner ordered supports simple (fun {_ _} => on) girth
  refine ⟨deleted,contained,valid,?_⟩
  intro other pass
  have best := optimal other pass
  have left := erasePieceIncidences_mass_add_loss simple univ deleted
  have right := erasePieceIncidences_mass_add_loss simple univ other
  rw [inter_eq_right.mpr contained] at left
  omega

/-- The colored incidence score for a mask that can vary by row.
On simple rows it equals the best mass among projection sections. -/
noncomputable def ownerColoredProjectionMass {n p s : ℕ} (paths : Fin p → List (Fin n))
    (mask : Finset (Fin p × Fin n)) (owner : Fin p → Fin s) : ℕ :=
  let kept := erasePieceIncidences paths mask
  projectSectionMaximumMass (fun i => (kept i).map (ownerColoredLabel kept owner (owner i))) Sigma.fst

/-- There is a supported mask attaining the highest colored incidence score
among all masks satisfying the local tests. -/
theorem exists_ownerColoredProjectionMass_maximum {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s) :
    ∃ mask⊆pieceIncidences paths univ, OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner ∧
      ∀ other, OwnerLocalIntervalRepair (erasePieceIncidences paths other) owner →
        ownerColoredProjectionMass paths other owner≤ownerColoredProjectionMass paths mask owner := by
  exact exists_ownerLocalRepair_max_of_rows_score paths owner (fun rows =>
    projectSectionMaximumMass (fun i => (rows i).map (ownerColoredLabel rows owner (owner i))) Sigma.fst)

/-- For interleaved high-girth supports, one supported mask and one
section attain the global maximum over locally valid masks within the
original row and vertex label budgets. -/
theorem exists_ownerColoredSection_repair_with_maximum_mass {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s)
    (supports : Fin s → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    ∃ mask⊆pieceIncidences paths univ,
      let kept := erasePieceIncidences paths mask
      OwnerLocalIntervalRepair kept owner ∧
      ∃ select : Fin n → OwnerColoredVertex kept owner, Function.RightInverse select Sigma.fst ∧
        let clean := projectSectionRows (fun i => (kept i).map (ownerColoredLabel kept owner (owner i)))
          Sigma.fst select
        (∀ i, (clean i).Sublist (paths i)) ∧
        (∀ ⦃i j x y⦄, i≠j → x∈clean i → x∈clean j → y∈clean i → y∈clean j → x=y) ∧
        HalfSixIntervalTrianglesSafe clean ∧
        (∑ i, (clean i).length)=ownerColoredProjectionMass paths mask owner ∧
        (∀ other, OwnerLocalIntervalRepair (erasePieceIncidences paths other) owner →
          ownerColoredProjectionMass paths other owner≤∑ i, (clean i).length) := by
  obtain ⟨mask,support,valid,maximal⟩ := exists_ownerColoredProjectionMass_maximum paths owner
  obtain ⟨select,inverse,sub,unique,safe,mass⟩ := exists_ownerColoredSection_repair_attaining_maximum
    paths (erasePieceIncidences paths mask) owner supports simple (erasePieceIncidences_sublist paths mask)
    (fun {_ _} => on) girth (fun {i j x y} => @valid.1 i j x y) valid.2
  exact ⟨mask,support,valid,select,inverse,sub,unique,safe,mass,
    fun other allowed => (maximal other allowed).trans_eq mass.symm⟩


/-- If the retained rows already pass the global interval test, the
colored projection retains them in full. -/
theorem ownerColoredProjectionMass_eq_kept_mass_of_erase_safe {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (mask : Finset (Fin p × Fin n)) (owner : Fin p → Fin s)
    (simple : ∀ i, (paths i).Nodup)
    (safe : HalfSixIntervalTrianglesSafe (erasePieceIncidences paths mask)) :
    ownerColoredProjectionMass paths mask owner=(∑ i, (erasePieceIncidences paths mask i).length) := by
  classical
  let kept := erasePieceIncidences paths mask
  let refined (i : Fin p) := (kept i).map (ownerColoredLabel kept owner (owner i))
  have keptSimple (i : Fin p) : (kept i).Nodup :=
    (erasePieceIncidences_sublist paths mask i).nodup (simple i)
  have separated := ownerTerminalConflictsSeparated_of_interval_safe kept owner
    (fun _ v => v) keptSimple (fun _ => Function.injective_id) (by simpa using safe)
  have one (v : Fin n) : ownerTerminalChromaticCopies kept owner v=1 := by
    apply le_antisymm
    · exact ownerTerminalChromaticCopies_le ⟨by decide,fun _ => 0,
        fun {_ _} hit => (separated hit rfl).elim⟩
    · exact (ownerTerminalChromaticCopies_spec kept owner v).1
  let select (v : Fin n) : OwnerColoredVertex kept owner :=
    ⟨v,⟨0,by rw [one]; decide⟩⟩
  have left (w : OwnerColoredVertex kept owner) : select w.fst=w := by
    rcases w with ⟨v,rank⟩
    change (⟨v,⟨0,_⟩⟩ : OwnerColoredVertex kept owner)=⟨v,rank⟩
    apply congrArg (Sigma.mk v)
    apply Fin.ext
    have bound : rank.val < 1 := rank.isLt.trans_le (one v).le
    exact (Nat.lt_one_iff.mp bound).symm
  have same (i : Fin p) : projectSectionRows refined Sigma.fst select i=kept i := by
    unfold projectSectionRows
    simp only [left,decide_true,List.filter_true,refined,List.map_map]
    change (kept i).map id=kept i
    simp
  have nodup (i : Fin p) : (refined i).Nodup :=
    ((erasePieceIncidences_sublist paths mask i).nodup (simple i)).map
      (fun _ _ equal => congrArg Sigma.fst equal)
  obtain ⟨chosen,inverse,mass⟩ := exists_projectSectionRows_attaining_maximum
    refined nodup Sigma.fst (ownerColoredProjection_surjective kept owner)
  have selected : chosen=select := by
    funext v
    exact (left (chosen v)).symm.trans (congrArg select (inverse v))
  rw [selected] at mass
  simpa only [same,ownerColoredProjectionMass] using mass.symm

/-- The mask and section optimization also realizes the maximum among
all globally safe supported incidence erasures on the original labels. -/
theorem exists_ownerColoredProjection_global_joint_optimum {n p s : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → Fin s)
    (supports : Fin s → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    ∃ deleted⊆pieceIncidences paths univ, HalfSixJointIncidenceCover paths deleted ∧
      (∀ other, HalfSixJointIncidenceCover paths other →
        (∑ i, (erasePieceIncidences paths other i).length)≤∑ i, (erasePieceIncidences paths deleted i).length) ∧
      ∃ mask⊆pieceIncidences paths univ,
        let kept := erasePieceIncidences paths mask
        OwnerLocalIntervalRepair kept owner ∧
        ∃ select : Fin n → OwnerColoredVertex kept owner, Function.RightInverse select Sigma.fst ∧
          erasePieceIncidences paths deleted=
            projectSectionRows (fun i => (kept i).map (ownerColoredLabel kept owner (owner i))) Sigma.fst select ∧
          (∑ i, (erasePieceIncidences paths deleted i).length)=ownerColoredProjectionMass paths mask owner ∧
          (∀ mask', OwnerLocalIntervalRepair (erasePieceIncidences paths mask') owner →
            ownerColoredProjectionMass paths mask' owner≤∑ i, (erasePieceIncidences paths deleted i).length) := by
  obtain ⟨mask,supported,localPass,select,inverse,sub,unique,safe,mass,maximal⟩ :=
    exists_ownerColoredSection_repair_with_maximum_mass paths owner supports simple (fun {_ _} => on) girth
  let kept := erasePieceIncidences paths mask
  let clean := projectSectionRows (fun i => (kept i).map (ownerColoredLabel kept owner (owner i))) Sigma.fst select
  obtain ⟨deleted,contained,valid,same,optimal⟩ := global_joint_optimum_of_local_section
    paths clean owner supports simple (fun {_ _} => on) girth sub (fun {i j x y} => @unique i j x y)
    safe (fun other => ownerColoredProjectionMass paths other owner) maximal (fun other => ownerColoredProjectionMass_eq_kept_mass_of_erase_safe paths other owner simple)
  refine ⟨deleted,contained,valid,optimal,mask,supported,localPass,select,inverse,same,?_,?_⟩
  · rw [same]
    exact mass
  · intro other pass
    rw [same]
    exact maximal other pass




namespace SourceAudit

private def removeRiverTerminal : Finset (Fin 6 × Fin 5) := {(3,2)}

private theorem no_delete : erasePieceIncidences benignHalfSixTriangleRows ∅=benignHalfSixTriangleRows := by
  funext i
  simp [erasePieceIncidences]

private theorem benign_disjoint : TemplateTerminalRolesDisjoint benignHalfSixTriangleRows := by
  intro bridge cycle earlier same
  have root : cycle.vertex 0=2 := same.symm.trans (benignHalfSixBridge_fields bridge).2.2.2
  have ordered := (benignHalfSixCycle_fields _ _ _ _ _ _ (cycle.step 0) (cycle.step 1) (cycle.step 2)).2 root
  rw [ordered.1,ordered.2] at earlier
  exact (by decide : ¬ (2 : Fin 6)<0) earlier

private theorem withoutTerminal_no_full_three :
    IsEmpty (Bridge (Before (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal)) 1) := by
  refine ⟨fun b => ?_⟩
  have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  let original := b.mapPaths id Function.injective_id
    (fun i _ _ => listBefore_of_sublist (simple i) (erasePieceIncidences_sublist _ _ i))
  have shape := benignHalfSixBridge_fields original
  have river : b.river=3 := shape.2.2.1
  have terminal : b.vertex 2=2 := shape.2.2.2
  have member := b.riverStep.2.1
  change b.vertex 2∈erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal b.river at member
  rw [river,terminal] at member
  exact (mem_erasePieceIncidences.mp member).2 (mem_singleton_self _)

private def rowsWithoutTerminal : Fin 6 → List (Fin 5) := ![[2,3],[3,4],[4,2],[0],[0,1],[1,2]]

private theorem removeRiverTerminal_exact :
    erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal=rowsWithoutTerminal := by
  funext i
  fin_cases i <;> simp [erasePieceIncidences,benignHalfSixTriangleRows,removeRiverTerminal,rowsWithoutTerminal]

private theorem benign_empty_charge :
    rankedSectionRetainedLossCharge benignHalfSixTriangleRows ∅ crossTerminalEmbed=3 := by
  rw [rankedSectionRetainedLossCharge_eq_of_disjoint _ _ _ (no_delete.symm ▸ benign_disjoint),
    no_delete,benignHalfSixTriangleRows_cross_support_one_duplicate.1,sum_singleton]
  decide +kernel

private theorem benign_terminal_no_collision :
    terminalCollisionLabels (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal)
      crossTerminalEmbed=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro v member
  obtain ⟨_,_,_,bridge,_,_,_,_⟩ := (mem_filter.mp member).2
  exact withoutTerminal_no_full_three.false bridge

private theorem benign_terminal_charge :
    rankedSectionRetainedLossCharge benignHalfSixTriangleRows removeRiverTerminal crossTerminalEmbed=0 := by
  have disjoint : TemplateTerminalRolesDisjoint (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal) :=
    fun b => (withoutTerminal_no_full_three.false b).elim
  rw [rankedSectionRetainedLossCharge_eq_of_disjoint _ _ _ disjoint,benign_terminal_no_collision,sum_empty]

/-- Even when the empty cover is feasible, an extra deletion can
improve the mass floor after projecting the ranked repair. -/
theorem benign_ranked_cover_one_deletion_improves_floor :
    ∃ mask : Finset (Fin 6 × Fin 5), mask.card=1 ∧
      HalfSixJointIncidenceCover benignHalfSixTriangleRows ∅ ∧
      HalfSixJointIncidenceCover benignHalfSixTriangleRows mask ∧
      2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows (∅ : Finset (Fin 6 × Fin 5)) j).length)=24 ∧
      2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows mask j).length)=22 ∧
      rankedSectionRetainedLossCharge benignHalfSixTriangleRows ∅ crossTerminalEmbed=3 ∧
      rankedSectionRetainedLossCharge benignHalfSixTriangleRows mask crossTerminalEmbed=0 ∧
      rankedSectionCertifiedMass benignHalfSixTriangleRows ∅ crossTerminalEmbed=21 ∧
      rankedSectionCertifiedMass benignHalfSixTriangleRows mask crossTerminalEmbed=22 := by
  have emptyCover := benignHalfSixTriangleRows_cross_support_empty_cover_fails.2.1
  have before : 2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows (∅ : Finset (Fin 6 × Fin 5)) j).length)=24 := by
    rw [no_delete]
    decide +kernel
  have after : 2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal j).length)=22 := by
    rw [removeRiverTerminal_exact]
    decide +kernel
  refine ⟨removeRiverTerminal,by decide,emptyCover,emptyCover.mono (empty_subset _),before,after,
    benign_empty_charge,benign_terminal_charge,?_,?_⟩
  · rw [rankedSectionCertifiedMass,before,benign_empty_charge]
  · rw [rankedSectionCertifiedMass,after,benign_terminal_charge]

/-- The extra deletion achieves the maximum certificate for this
two-support example. Any nonempty supported mask costs at least two
incidences across the two copies. -/
theorem benign_ranked_cover_optimal_floor :
    ∃ mask⊆pieceIncidences benignHalfSixTriangleRows univ,
      HalfSixJointIncidenceCover benignHalfSixTriangleRows mask ∧
      rankedSectionCertifiedMass benignHalfSixTriangleRows mask crossTerminalEmbed=22 ∧
      ∀ other, rankedSectionCertifiedMass benignHalfSixTriangleRows other crossTerminalEmbed≤22 := by
  classical
  have emptyCover := benignHalfSixTriangleRows_cross_support_empty_cover_fails.2.1
  have supported : removeRiverTerminal⊆pieceIncidences benignHalfSixTriangleRows univ := by
    intro pair member
    have eq : pair=((3,2) : Fin 6 × Fin 5) := mem_singleton.mp member
    rw [eq]
    exact mem_pieceIncidences.mpr ⟨mem_univ _,by decide⟩
  have mass : (∑ i, (benignHalfSixTriangleRows i).length)=12 := by decide +kernel
  refine ⟨removeRiverTerminal,supported,emptyCover.mono (empty_subset _),?_,?_⟩
  · rw [rankedSectionCertifiedMass,benign_terminal_charge,removeRiverTerminal_exact]
    decide +kernel
  · intro other
    let ground := pieceIncidences benignHalfSixTriangleRows univ
    by_cases none : other ∩ ground=∅
    · have noErasure : erasePieceIncidences benignHalfSixTriangleRows other=benignHalfSixTriangleRows := by
        rw [← erasePieceIncidences_inter_pieceIncidences,show other ∩ ground=∅ from none,no_delete]
      have charge : rankedSectionRetainedLossCharge benignHalfSixTriangleRows other crossTerminalEmbed=3 := by
        simpa only [rankedSectionRetainedLossCharge,no_delete,noErasure] using benign_empty_charge
      rw [rankedSectionCertifiedMass,noErasure,charge,mass]
      decide
    · have removed : 0<(other ∩ ground).card := card_pos.mpr (nonempty_iff_ne_empty.mpr none)
      have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
      have balance := erasePieceIncidences_mass_add_loss simple univ other
      rw [mass,inter_comm] at balance
      change (∑ i, (erasePieceIncidences benignHalfSixTriangleRows other i).length)+(other ∩ ground).card=12 at balance
      exact (Nat.sub_le _ _).trans (by omega)

/-- For the two supports with exactly one common original vertex and one
conflict there, the exact score loses the smaller of the two local degrees. -/
theorem rankedSectionProjectionMass_crossTerminal_of_one_conflict {t : ℕ}
    (template : Fin t → List (Fin 5)) (deleted : Finset (Fin t × Fin 5))
    (simple : ∀ i, (template i).Nodup)
    (disjoint : TemplateTerminalRolesDisjoint (erasePieceIncidences template deleted))
    (collision : terminalCollisionLabels (erasePieceIncidences template deleted) crossTerminalEmbed={3}) :
    let kept := erasePieceIncidences template deleted
    let degree (x : Fin 5) := (occurrences (fun i => (kept i).toFinset) x).card
    rankedSectionProjectionMass template deleted crossTerminalEmbed+min (degree 3) (degree 2)=
      2*(∑ i, (kept i).length) := by
  classical
  let kept := erasePieceIncidences template deleted
  let refined := rankedTerminalEmbedding kept crossTerminalEmbed
  let project := rankedTerminalProjection kept crossTerminalEmbed
  let fiber (v : Fin 9) := univ.filter fun w => project w=v
  let a := refined 0 3
  let b := refined 1 2
  have separate : a ≠ b := by
    have member : (3:Fin 9) ∈ terminalCollisionLabels kept crossTerminalEmbed := by simp [kept,collision]
    obtain ⟨g,h,earlier,bridge,cycle,reverse,atBridge,atCycle⟩ := (mem_filter.mp member).2
    have g0 : g=0 := Fin.ext (by have le := h.isLt; have lt : g.val<h.val := earlier; omega)
    have h1 : h=1 := Fin.ext (by have le := h.isLt; have lt : g.val<h.val := earlier; omega)
    subst g
    subst h
    have root : cycle.vertex 0=3 := (crossTerminalEmbed 0).injective atCycle
    have terminal : bridge.vertex 2=2 := (crossTerminalEmbed 1).injective atBridge
    intro equal
    have meets : refined 1 (bridge.vertex 2)=refined 0 (cycle.vertex 0) := by
      rw [root,terminal]
      exact equal.symm
    exact (not_lt_of_ge
      (rankedTerminalEmbedding_roles kept crossTerminalEmbed (by decide) bridge cycle meets)) reverse
  have atA : project a=3 := rankedTerminalEmbedding_projects kept crossTerminalEmbed 0 3
  have atB : project b=3 := rankedTerminalEmbedding_projects kept crossTerminalEmbed 1 2
  have double : fiber 3={a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · intro w member
      rcases mem_insert.mp member with eq | eq
      · exact mem_filter.mpr ⟨mem_univ _,eq ▸ atA⟩
      · exact mem_filter.mpr ⟨mem_univ _,mem_singleton.mp eq ▸ atB⟩
    · rw [show (fiber 3).card=terminalRefinementCopiesAt kept crossTerminalEmbed 3 from
        rankedTerminalProjection_card_fiber kept crossTerminalEmbed 3,
        terminalRefinementCopiesAt_eq_of_disjoint kept crossTerminalEmbed 3 disjoint,
        show terminalCollisionLabels kept crossTerminalEmbed={3} from collision,
        ite_eq_left (mem_singleton_self 3),card_insert_of_notMem (by simpa using separate),card_singleton]
  have single (v : Fin 9) (different : v ≠ 3) : (fiber v).card=1 := by
    change (univ.filter fun w => rankedTerminalProjection kept crossTerminalEmbed w=v).card=1
    rw [rankedTerminalProjection_card_fiber,terminalRefinementCopiesAt_eq_of_disjoint kept crossTerminalEmbed v disjoint,
      show terminalCollisionLabels kept crossTerminalEmbed={3} from collision,
      ite_eq_right (by simpa using different)]
  have ownerOfA (g : Fin 2) (x : Fin 5) (equal : refined g x=a) : g=0 := by
    have ambient : crossTerminalEmbed g x=3 :=
      (rankedTerminalEmbedding_projects kept crossTerminalEmbed g x).symm.trans
        ((congrArg project equal).trans atA)
    fin_cases g
    · rfl
    · have x2 : x=2 := (crossTerminalEmbed 1).injective ambient
      subst x
      exact (separate equal.symm).elim
  have ownerOfB (g : Fin 2) (x : Fin 5) (equal : refined g x=b) : g=1 := by
    have ambient : crossTerminalEmbed g x=3 :=
      (rankedTerminalEmbedding_projects kept crossTerminalEmbed g x).symm.trans
        ((congrArg project equal).trans atB)
    fin_cases g
    · have x3 : x=3 := (crossTerminalEmbed 0).injective ambient
      subst x
      exact (separate equal).elim
    · rfl
  have nodup (i : Fin (2*t)) : (supportTemplateRows kept refined i).Nodup :=
    ((erasePieceIncidences_sublist template deleted _).nodup
      (simple (finProdFinEquiv.symm i).2)).map (refined (finProdFinEquiv.symm i).1).injective
  have balance := projectSectionMaximumMass_add_min_of_one_double
    (supportTemplateRows kept refined) project 3 a b separate double single nodup
  dsimp only at balance
  rw [supportTemplateRows_degree_of_exclusive_owner kept refined 0 3 ownerOfA,
    supportTemplateRows_degree_of_exclusive_owner kept refined 1 2 ownerOfB,
    supportTemplateRows_length_sum] at balance
  exact balance

theorem benign_ranked_cover_empty_exact_mass :
    rankedSectionProjectionMass benignHalfSixTriangleRows ∅ crossTerminalEmbed=22 := by
  have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  have balance := rankedSectionProjectionMass_crossTerminal_of_one_conflict benignHalfSixTriangleRows
    ∅ simple (no_delete.symm ▸ benign_disjoint)
    (no_delete.symm ▸ benignHalfSixTriangleRows_cross_support_one_duplicate.1)
  dsimp only at balance
  rw [no_delete] at balance
  have arithmetic :
      min (occurrences (fun i => (benignHalfSixTriangleRows i).toFinset) 3).card
        (occurrences (fun i => (benignHalfSixTriangleRows i).toFinset) 2).card=2 ∧
      2*(∑ i, (benignHalfSixTriangleRows i).length)=24 := by decide +kernel
  rw [arithmetic.1,arithmetic.2] at balance
  omega

/-- The empty mask already attains the exact optimum. The one-deletion
mask raises the certificate while keeping the same exact optimum. -/
theorem benign_ranked_cover_exact_mass_comparison :
    ∃ mask : Finset (Fin 6 × Fin 5), mask.card=1 ∧
      HalfSixJointIncidenceCover benignHalfSixTriangleRows ∅ ∧
      HalfSixJointIncidenceCover benignHalfSixTriangleRows mask ∧
      rankedSectionProjectionMass benignHalfSixTriangleRows ∅ crossTerminalEmbed=22 ∧
      rankedSectionProjectionMass benignHalfSixTriangleRows mask crossTerminalEmbed=22 ∧
      ∀ other, rankedSectionProjectionMass benignHalfSixTriangleRows other crossTerminalEmbed≤22 := by
  classical
  let template := benignHalfSixTriangleRows
  have simple : ∀ i, (template i).Nodup := by decide
  have emptyCover := benignHalfSixTriangleRows_cross_support_empty_cover_fails.2.1
  refine ⟨removeRiverTerminal,by decide,emptyCover,emptyCover.mono (empty_subset _),
    benign_ranked_cover_empty_exact_mass,?_,?_⟩
  · rw [rankedSectionProjectionMass_eq_kept_mass_of_no_collision template _ _ simple
      benign_terminal_no_collision,removeRiverTerminal_exact]
    decide +kernel
  · intro other
    have upper := rankedSectionProjectionMass_le_max_empty_and_one_deletion template other crossTerminalEmbed simple
    have mass : (∑ i, (template i).length)=12 := by decide +kernel
    change _≤max (rankedSectionProjectionMass benignHalfSixTriangleRows ∅ crossTerminalEmbed)
      (2*((∑ i, (template i).length)-1)) at upper
    rw [benign_ranked_cover_empty_exact_mass,mass] at upper
    exact upper

end SourceAudit

end OnlineReachabilityPreservers
