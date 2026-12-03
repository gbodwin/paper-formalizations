import OnlineReachabilityPreservers.HalfSixCombinedCoverCharge
import OnlineReachabilityPreservers.HighGirthRankedTerminalRefinement

/-! Return a refined half-six repair to its original vertex budget. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Retain the selected representative of each original vertex. -/
def projectSectionRows {I V W : Type*} [DecidableEq W] (kept : I → List W)
    (project : W → V) (select : V → W) (i : I) : List V :=
  ((kept i).filter fun w => decide (select (project w)=w)).map project

private theorem projectSectionRows_map_select {I V W : Type*} [DecidableEq W] (kept : I → List W)
    (project : W → V) (select : V → W) (i : I) :
    (projectSectionRows kept project select i).map select=
      (kept i).filter fun w => decide (select (project w)=w) := by
  let filtered := (kept i).filter fun w => decide (select (project w)=w)
  change ((filtered.map project).map select)=filtered
  rw [List.map_map]
  calc
    _ = filtered.map id := by
      apply List.map_congr_left
      intro w present
      have retained := (List.mem_filter.mp present).2
      simpa only [Function.comp_apply,decide_eq_true_eq,id_eq] using retained
    _ = filtered := by simp

/-- A projected selection of repaired rows has unique intersections and
safe intervals within the original row and vertex labels. -/
theorem projectSectionRows_properties {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W]
    (paths : I → List V) (refined kept : I → List W)
    (project : W → V) (select : V → W) (inverse : Function.RightInverse select project)
    (maps : ∀ i, (refined i).map project=paths i)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (refined i))
    (unique : ∀ ⦃i j x y⦄, i≠j → x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (safe : HalfSixIntervalTrianglesSafe kept) :
    let out := projectSectionRows kept project select
    (∀ i, (out i).Sublist (paths i)) ∧
    (∀ ⦃i j x y⦄, i≠j → x∈out i → x∈out j → y∈out i → y∈out j → x=y) ∧
    HalfSixIntervalTrianglesSafe out := by
  classical
  let filtered (i : I) := (kept i).filter fun w => decide (select (project w)=w)
  let out := projectSectionRows kept project select
  have filterSub (i : I) : (filtered i).Sublist (kept i) := List.filter_sublist
  have inputSimple (i : I) : (refined i).Nodup := by
    have mapped : ((refined i).map project).Nodup := (maps i).symm ▸ simple i
    exact mapped.of_map _
  have keptSimple (i : I) : (kept i).Nodup := (sub i).nodup (inputSimple i)
  have recover (i : I) : (out i).map select=filtered i :=
    projectSectionRows_map_select kept project select i
  have step {i x y} (h : Before out i x y) : Before kept i (select x) (select y) := by
    have simpleMap : ((out i).map select).Nodup := (recover i).symm ▸ (filterSub i).nodup (keptSimple i)
    have onFiltered : Before filtered i (select x) (select y) := by
      simpa only [SourceAudit.BeforeIn,recover i] using listBefore_map select simpleMap h
    exact listBefore_of_sublist (keptSimple i) (filterSub i) onFiltered
  have present {i x} (on : x∈out i) : select x∈kept i := by
    have mapped : select x∈(out i).map select := List.mem_map.mpr ⟨x,on,rfl⟩
    rw [recover i] at mapped
    exact (filterSub i).subset mapped
  refine ⟨fun i => ?_,?_,safe.of_projection (OrderIso.refl I).toOrderEmbedding select (fun {_ _ _} => step)⟩
  · rw [← maps i]
    exact ((filterSub i).trans (sub i)).map project
  · intro i j x y different xi xj yi yj
    have same := unique different (present xi) (present xj) (present yi) (present yj)
    exact (inverse x).symm.trans ((congrArg project same).trans (inverse y))

theorem mem_projectSectionRows {I V W : Type*} [DecidableEq W] {kept : I → List W}
    {project : W → V} {select : V → W} (inverse : Function.RightInverse select project)
    {i : I} {v : V} : v∈projectSectionRows kept project select i ↔ select v∈kept i := by
  constructor
  · intro present
    obtain ⟨w,inList,eq⟩ := List.mem_map.mp present
    obtain ⟨on,which⟩ := List.mem_filter.mp inList
    rw [← eq,(of_decide_eq_true which : select (project w)=w)]
    exact on
  · intro present
    refine List.mem_map.mpr ⟨select v,List.mem_filter.mpr ⟨present,?_⟩,inverse v⟩
    rw [inverse v]
    exact decide_eq_true rfl


private theorem projectSectionRows_degree {I V W : Type*}
    [Fintype I] [DecidableEq V] [DecidableEq W] (kept : I → List W)
    (project : W → V) (select : V → W) (inverse : Function.RightInverse select project) (v : V) :
    (occurrences (fun i => (projectSectionRows kept project select i).toFinset) v).card=
      (occurrences (fun i => (kept i).toFinset) (select v)).card := by
  congr 1
  ext i
  simp only [mem_occurrences,List.mem_toFinset]
  exact mem_projectSectionRows inverse

private theorem projectSectionRows_nodup {I V W : Type*} [DecidableEq W]
    (kept : I → List W) (project : W → V) (select : V → W) (i : I)
    (simple : (kept i).Nodup) : (projectSectionRows kept project select i).Nodup := by
  have filtered := List.Nodup.filter (fun w => decide (select (project w)=w)) simple
  rw [← projectSectionRows_map_select kept project select i] at filtered
  exact filtered.of_map _

private theorem exists_projectSectionRows_with_fiber_bounds {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (simple : ∀ i, (kept i).Nodup)
    (project : W → V) (onto : Function.Surjective project) :
    let weight (w : W) := (occurrences (fun i => (kept i).toFinset) w).card
    let fiber (v : V) := univ.filter fun w => project w=v
    ∃ select : V → W, Function.RightInverse select project ∧
      let out := projectSectionRows kept project select
      (∀ i, (out i).Nodup) ∧
      (∑ v, ∑ w ∈ fiber v, weight w)=(∑ i, (kept i).length) ∧
      (∀ v, (∑ w ∈ fiber v, weight w)≤(fiber v).card *
        (occurrences (fun i => (out i).toFinset) v).card) ∧
      ∀ v, weight (select v)=(fiber v).sup weight := by
  classical
  let fiber (v : V) := univ.filter fun w => project w=v
  let weight (w : W) := (occurrences (fun i => (kept i).toFinset) w).card
  have nonempty (v : V) : (fiber v).Nonempty := by
    obtain ⟨w,equal⟩ := onto v
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,equal⟩⟩
  choose select selected maximum using (fun v => exists_max_image (fiber v) weight (nonempty v))
  have inverse : Function.RightInverse select project := fun v => (mem_filter.mp (selected v)).2
  let out := projectSectionRows kept project select
  have eqWeights (v : V) : (occurrences (fun i => (out i).toFinset) v).card=weight (select v) :=
    projectSectionRows_degree kept project select inverse v
  have outSimple (i : I) : (out i).Nodup := projectSectionRows_nodup kept project select i (simple i)
  have unweighted : (∑ v, ∑ w ∈ fiber v, weight w)=∑ i, (kept i).length := by
    calc
      _ = ∑ w, weight w := sum_fiberwise_of_maps_to (g := project) (t := univ) (by simp) weight
      _ = _ := by
        simp only [weight,sum_occurrences]
        exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  refine ⟨select,inverse,outSimple,unweighted,?_,?_⟩
  · intro v
    change (∑ w ∈ fiber v, weight w)≤(fiber v).card * (occurrences (fun i => (out i).toFinset) v).card
    rw [eqWeights]
    exact (sum_le_sum (maximum v)).trans_eq (by simp)
  · intro v
    change weight (select v)=(fiber v).sup weight
    exact le_antisymm (Finset.le_sup (f := weight) (selected v)) (Finset.sup_le_iff.mpr (maximum v))

/-- Choose the most frequent refined copy over each original vertex.
The mass of the supplied refined rows is at most the sum of surviving
degrees weighted by the projection fiber sizes. -/
theorem exists_projectSectionRows_of_max_degree {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (simple : ∀ i, (kept i).Nodup)
    (project : W → V) (onto : Function.Surjective project) :
    ∃ select : V → W, Function.RightInverse select project ∧
      let out := projectSectionRows kept project select
      (∀ i, (out i).Nodup) ∧
      (∑ i, (kept i).length) ≤
        ∑ v, (univ.filter (fun w => project w=v)).card *
          (occurrences (fun i => (out i).toFinset) v).card := by
  obtain ⟨select,inverse,outSimple,total,pointwise,_⟩ :=
    exists_projectSectionRows_with_fiber_bounds kept simple project onto
  exact ⟨select,inverse,outSimple,total.symm.le.trans (sum_le_sum fun v _ => pointwise v)⟩

private theorem projectSectionRows_mass_floor {I V : Type*}
    [Fintype I] [Fintype V] [DecidableEq V] (repaired : I → List V)
    (simple : ∀ i, (repaired i).Nodup) {K d : ℕ} (copies : V → ℕ)
    (weighted : K≤∑ v, copies v*(occurrences (fun i => (repaired i).toFinset) v).card)
    (fibers : ∀ v, copies v≤d) :
    K≤d*(∑ i, (repaired i).length) :=
  weighted.trans (calc
    _ ≤ ∑ v, d*(occurrences (fun i => (repaired i).toFinset) v).card :=
      sum_le_sum (fun v _ => Nat.mul_le_mul_right _ (fibers v))
    _ = _ := by simp only [← mul_sum,sum_occurrences,List.toFinset_card_of_nodup (simple _)])

/-- Projection loses exactly the incidences on unselected refined labels. -/
theorem projectSectionRows_mass_add_unselected {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (project : W → V) (select : V → W) (inverse : Function.RightInverse select project)
    (simple : ∀ i, (kept i).Nodup) (outSimple : ∀ i, (projectSectionRows kept project select i).Nodup) :
    let weight (w : W) := (occurrences (fun i => (kept i).toFinset) w).card
    let unselected := (univ : Finset W) \ univ.image select
    (∑ i, (projectSectionRows kept project select i).length)+(∑ w ∈ unselected, weight w)=
      ∑ i, (kept i).length := by
  let weight (w : W) := (occurrences (fun i => (kept i).toFinset) w).card
  let chosen := (univ : Finset V).image select
  have same (v : V) : (occurrences (fun i => (projectSectionRows kept project select i).toFinset) v).card=
      weight (select v) := projectSectionRows_degree kept project select inverse v
  have chosenMass : (∑ w ∈ chosen, weight w)=∑ i, (projectSectionRows kept project select i).length := by
    rw [sum_image (fun _ _ _ _ eq => inverse.injective eq)]
    simp only [← same,sum_occurrences,List.toFinset_card_of_nodup (outSimple _)]
  have allMass : (∑ w, weight w)=∑ i, (kept i).length := by
    simp only [weight,sum_occurrences,List.toFinset_card_of_nodup (simple _)]
  change (∑ i, (projectSectionRows kept project select i).length)+
    (∑ w ∈ (univ : Finset W) \ chosen, weight w)=∑ i, (kept i).length
  rw [← chosenMass,← allMass,add_comm]
  exact sum_sdiff (subset_univ chosen)

/-- One copy is kept per original label, so only the extra labels
can contribute to the additive loss. -/
theorem projectSectionRows_mass_loss_le_extra_labels {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (project : W → V) (select : V → W) (inverse : Function.RightInverse select project)
    (simple : ∀ i, (kept i).Nodup) (outSimple : ∀ i, (projectSectionRows kept project select i).Nodup)
    (D : ℕ) (degrees : ∀ w, (occurrences (fun i => (kept i).toFinset) w).card≤D) :
    (∑ i, (kept i).length)≤(∑ i, (projectSectionRows kept project select i).length)+
      D*(Fintype.card W-Fintype.card V) := by
  let chosen := (univ : Finset V).image select
  have count : ((univ : Finset W) \ chosen).card=Fintype.card W-Fintype.card V := by
    rw [card_sdiff_of_subset (subset_univ chosen)]
    simp only [chosen,card_univ,card_image_of_injective _ inverse.injective]
  have exact := projectSectionRows_mass_add_unselected kept project select inverse simple outSimple
  change (∑ i, (projectSectionRows kept project select i).length)+
    (∑ w ∈ (univ : Finset W) \ chosen, (occurrences (fun i => (kept i).toFinset) w).card)=_ at exact
  refine exact.ge.trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ w ∈ (univ : Finset W) \ chosen, D := sum_le_sum (fun w _ => degrees w)
    _ = _ := by simp [count,Nat.mul_comm]


/-- Every refined copy occurs only on rows containing its original vertex. -/
theorem projected_repair_degree_le_original {I V W : Type*}
    [Fintype I] [DecidableEq V] [DecidableEq W]
    (paths : I → List V) (refined kept : I → List W) (project : W → V)
    (maps : ∀ i, (refined i).map project=paths i)
    (sub : ∀ i, (kept i).Sublist (refined i)) (w : W) :
    (occurrences (fun i => (kept i).toFinset) w).card≤
      (occurrences (fun i => (paths i).toFinset) (project w)).card := by
  apply card_le_card
  intro i present
  have inKept : w∈kept i := List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp present)
  have original : project w∈(refined i).map project := List.mem_map.mpr ⟨w,(sub i).subset inKept,rfl⟩
  rw [maps i] at original
  exact mem_occurrences.mpr (List.mem_toFinset.mpr original)


/-- Each kept row has at most one label from a given projection fiber. -/
theorem projected_repair_fiber_degree_eq {I V W : Type*}
    [Fintype I] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (project : W → V)
    (simple : ∀ i, ((kept i).map project).Nodup) (v : V) :
    (∑ w ∈ univ.filter (fun w => project w=v), (occurrences (fun i => (kept i).toFinset) w).card)=
      (occurrences (fun i => ((kept i).map project).toFinset) v).card := by
  classical
  have injective (i : I) : Set.InjOn project {w | w∈kept i} :=
    ((List.nodup_map_iff_inj_on ((simple i).of_map _)).mp (simple i))
  simp only [occurrences,card_filter,List.mem_toFinset]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases on : v∈(kept i).map project
  · obtain ⟨w,present,rfl⟩ := List.mem_map.mp on
    apply (sum_eq_single w ?_ ?_).trans
    · simp [present,on]
    · intro x inside different
      have same := (mem_filter.mp inside).2
      rw [ite_eq_right]
      exact fun inRow => (different (injective i inRow present same)).elim
    · exact fun missing => (missing (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim
  · rw [show (if v∈(kept i).map project then 1 else 0)=0 by simp [on]]
    apply sum_eq_zero
    intro w inside
    rw [ite_eq_right]
    intro present
    exact (on (List.mem_map.mpr ⟨w,present,(mem_filter.mp inside).2⟩)).elim

/-- Summed degrees in a refined fiber fit in the original degree, since
no simple input row admits two representatives of the same label. -/
theorem projected_repair_fiber_degree_le_original {I V W : Type*}
    [Fintype I] [Fintype W] [DecidableEq V] [DecidableEq W]
    (paths : I → List V) (refined kept : I → List W) (project : W → V)
    (simple : ∀ i, (paths i).Nodup) (maps : ∀ i, (refined i).map project=paths i)
    (sub : ∀ i, (kept i).Sublist (refined i)) (v : V) :
    (∑ w ∈ univ.filter (fun w => project w=v), (occurrences (fun i => (kept i).toFinset) w).card)≤
      (occurrences (fun i => (paths i).toFinset) v).card := by
  have projectedSub (i : I) : ((kept i).map project).Sublist (paths i) := maps i ▸ (sub i).map project
  rw [projected_repair_fiber_degree_eq kept project (fun i => (projectedSub i).nodup (simple i))]
  apply card_le_card
  intro i present
  rw [mem_occurrences,List.mem_toFinset] at present ⊢
  exact (projectedSub i).subset present

private theorem fiber_loss_le_proportional_charge {s chosen budget copies : ℕ}
    (positive : 0<copies) (weighted : s≤copies*chosen) (atMost : s≤budget) :
    s≤chosen+((copies-1)*budget)/copies := by
  have charge : (s-chosen)*copies≤(copies-1)*budget := calc
    _ = s*copies-chosen*copies := Nat.sub_mul _ _ _
    _ ≤ s*copies-s := Nat.sub_le_sub_left (by simpa [Nat.mul_comm] using weighted) _
    _ = (copies-1)*s := by rw [Nat.sub_mul,one_mul,Nat.mul_comm s copies]
    _ ≤ _ := Nat.mul_le_mul_left _ atMost
  have bound := (Nat.le_div_iff_mul_le positive).mpr charge
  omega

/-- The integral loss budget obtained from original degrees and fiber sizes. -/
def projectSectionLossCharge {V : Type*} [Fintype V] (copies degree : V → ℕ) : ℕ :=
  ∑ v, ((copies v-1)*degree v)/copies v

/-- A fiber can lose at most half of the original degree per extra label,
regardless of how many copies were made. -/
theorem proportional_loss_le_half_degree_times_extra {V : Type*} [Fintype V]
    (copies degree : V → ℕ) (D : ℕ) (positive : ∀ v, 0<copies v)
    (degreeBound : ∀ v, degree v≤D) :
    projectSectionLossCharge copies degree≤
      (D/2)*((∑ v, copies v)-Fintype.card V) := by
  classical
  unfold projectSectionLossCharge
  have count : (∑ v, (copies v-1))=(∑ v, copies v)-Fintype.card V := by
    have pointwise (v : V) : (copies v-1)+1=copies v := by have p := positive v; omega
    have total : (∑ v, (copies v-1)) + Fintype.card V=∑ v, copies v := calc
      _ = ∑ v, ((copies v-1)+1) := by simp [sum_add_distrib]
      _ = _ := sum_congr rfl (fun v _ => pointwise v)
    omega
  calc
    _ ≤ ∑ v, (D/2)*(copies v-1) := by
      apply sum_le_sum
      intro v _
      have twoOrOne : copies v=1 ∨ 2≤copies v := by have p := positive v; omega
      rcases twoOrOne with one | two
      · simp [one]
      · apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul (positive v)).mpr
        calc
          _ ≤ (copies v-1)*(2*(D/2)+1) :=
            Nat.mul_le_mul_left _ ((degreeBound v).trans (by omega))
          _ = (copies v-1)*(2*(D/2))+(copies v-1) := by ring
          _ ≤ (copies v-1)*(copies v*(D/2))+(copies v-1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two)) _
          _ < (copies v-1)*(copies v*(D/2))+copies v := by omega
          _ = _ := by rw [Nat.succ_eq_add_one]; ring
    _ = _ := by rw [← mul_sum,count]

/-- The charge uses the original degrees and the copies required after
erasing the supplied local mask. -/
noncomputable def rankedSectionLossCharge {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) : ℕ :=
  projectSectionLossCharge (terminalRefinementCopiesAt (erasePieceIncidences template deleted) embed)
    (fun v => (occurrences (fun i => (supportTemplateRows template embed i).toFinset) v).card)

/-- With disjoint terminal roles, only conflicting ambient vertices
contribute, each by half its original degree rounded down. -/
theorem rankedSectionLossCharge_eq_of_disjoint {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (disjoint : TemplateTerminalRolesDisjoint (erasePieceIncidences template deleted)) :
    rankedSectionLossCharge template deleted embed=
      ∑ v ∈ terminalCollisionLabels (erasePieceIncidences template deleted) embed,
        (occurrences (fun i => (supportTemplateRows template embed i).toFinset) v).card/2 := by
  classical
  unfold rankedSectionLossCharge projectSectionLossCharge
  rw [show terminalCollisionLabels (erasePieceIncidences template deleted) embed=
    univ.filter (fun v => v∈terminalCollisionLabels (erasePieceIncidences template deleted) embed) by simp,
    sum_filter]
  apply sum_congr rfl
  intro v _
  rw [terminalRefinementCopiesAt_eq_of_disjoint _ _ _ disjoint]
  by_cases present : v∈terminalCollisionLabels (erasePieceIncidences template deleted) embed
  · simp [present]
  · simp [present]

/-- Embedding into the refined labels and then projecting to the original labels recovers the original rows. -/
theorem rankedProjection_supportTemplateRows {n t u m : ℕ} (paths kept : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (i : Fin (n*t)) :
    ((supportTemplateRows kept (rankedTerminalEmbedding paths embed) i).map
      (rankedTerminalProjection paths embed))=supportTemplateRows kept embed i := by
  change ((kept (finProdFinEquiv.symm i).2).map
    (rankedTerminalEmbedding paths embed (finProdFinEquiv.symm i).1)).map
      (rankedTerminalProjection paths embed)=
    (kept (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1)
  rw [List.map_map]
  apply List.map_congr_left
  exact fun x _ => rankedTerminalEmbedding_projects paths embed _ x

/-- The summed degree in a refined fiber is the degree on the erased original rows. -/
theorem rankedRetainedFiberDegree_eq {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (simple : ∀ i, (template i).Nodup) (v : Fin m) :
    let kept := erasePieceIncidences template deleted
    let project := rankedTerminalProjection kept embed
    (∑ w ∈ univ.filter (fun w => project w=v),
      (occurrences (fun i => (supportTemplateRows kept (rankedTerminalEmbedding kept embed) i).toFinset) w).card)=
      (occurrences (fun i => (supportTemplateRows kept embed i).toFinset) v).card := by
  let kept := erasePieceIncidences template deleted
  let lifted := supportTemplateRows kept (rankedTerminalEmbedding kept embed)
  let project := rankedTerminalProjection kept embed
  have projected (i : Fin (n*t)) : (lifted i).map project=supportTemplateRows kept embed i :=
    rankedProjection_supportTemplateRows kept kept embed i
  have mappedSimple (i : Fin (n*t)) : ((lifted i).map project).Nodup := by
    rw [projected i]
    exact ((erasePieceIncidences_sublist template deleted (finProdFinEquiv.symm i).2).nodup
      (simple (finProdFinEquiv.symm i).2)).map (embed (finProdFinEquiv.symm i).1).injective
  simpa only [projected] using projected_repair_fiber_degree_eq lifted project mappedSimple v

theorem projectSectionLossCharge_mono_degrees {V : Type*} [Fintype V]
    (copies lower upper : V → ℕ) (fit : ∀ v, lower v≤upper v) :
    projectSectionLossCharge copies lower≤projectSectionLossCharge copies upper :=
  sum_le_sum (fun v _ => Nat.div_le_div_right (Nat.mul_le_mul_left _ (fit v)))

/-- Charge each vertex using the degree after applying the local mask.
The copy counts are computed from that same erased template. -/
noncomputable def rankedSectionRetainedLossCharge {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) : ℕ :=
  let kept := erasePieceIncidences template deleted
  projectSectionLossCharge (terminalRefinementCopiesAt kept embed)
    (fun v => (occurrences (fun i => (supportTemplateRows kept embed i).toFinset) v).card)

/-- The surviving-degree charge never exceeds the original-degree
charge with those same copy counts. -/
theorem rankedSectionRetainedLossCharge_le {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) :
    rankedSectionRetainedLossCharge template deleted embed≤rankedSectionLossCharge template deleted embed := by
  unfold rankedSectionRetainedLossCharge rankedSectionLossCharge
  apply projectSectionLossCharge_mono_degrees
  intro v
  apply card_le_card
  intro i member
  simp only [mem_occurrences,List.mem_toFinset] at member ⊢
  let p := finProdFinEquiv.symm i
  exact ((erasePieceIncidences_sublist template deleted p.2).map (embed p.1)).subset member

/-- With disjoint terminal roles after erasure, each conflicting vertex
contributes half its surviving degree rounded down. -/
theorem rankedSectionRetainedLossCharge_eq_of_disjoint {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (disjoint : TemplateTerminalRolesDisjoint (erasePieceIncidences template deleted)) :
    rankedSectionRetainedLossCharge template deleted embed=
      ∑ v ∈ terminalCollisionLabels (erasePieceIncidences template deleted) embed,
        (occurrences (fun i => (supportTemplateRows (erasePieceIncidences template deleted) embed i).toFinset) v).card/2 := by
  have noDelete : erasePieceIncidences (erasePieceIncidences template deleted) ∅=erasePieceIncidences template deleted := by
    funext i
    simp [erasePieceIncidences]
  simpa only [rankedSectionRetainedLossCharge,rankedSectionLossCharge,noDelete] using
    rankedSectionLossCharge_eq_of_disjoint (erasePieceIncidences template deleted) ∅ embed (noDelete.symm ▸ disjoint)

/-- Sum the largest surviving degree in every fiber. -/
def projectSectionMaximumMass {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (project : W → V) : ℕ :=
  ∑ v, (univ.filter (fun w => project w=v)).sup
    (fun w => (occurrences (fun i => (kept i).toFinset) w).card)

theorem projectSectionRows_mass_le_maximum {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (project : W → V) (select : V → W) (inverse : Function.RightInverse select project)
    (simple : ∀ i, (kept i).Nodup) :
    (∑ i, (projectSectionRows kept project select i).length)≤projectSectionMaximumMass kept project := by
  let out := projectSectionRows kept project select
  have outSimple (i : I) : (out i).Nodup := projectSectionRows_nodup kept project select i (simple i)
  have mass : (∑ v, (occurrences (fun i => (out i).toFinset) v).card)=(∑ i, (out i).length) := by
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (outSimple i)
  rw [← mass,projectSectionMaximumMass]
  apply sum_le_sum
  intro v _
  rw [projectSectionRows_degree kept project select inverse v]
  have present : select v∈univ.filter (fun w => project w=v) :=
    mem_filter.mpr ⟨mem_univ _,inverse v⟩
  exact Finset.le_sup (f := fun w => (occurrences (fun i => (kept i).toFinset) w).card) present

/-- Exact best mass among sections of the projection of the masked
ranked copy, before imposing width and peeling caps. -/
noncomputable def rankedSectionProjectionMass {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) : ℕ :=
  let kept := erasePieceIncidences template deleted
  projectSectionMaximumMass (supportTemplateRows kept (rankedTerminalEmbedding kept embed))
    (rankedTerminalProjection kept embed)

/-- Every section of the masked ranked rows obeys the exact mass bound. -/
theorem rankedSectionRows_mass_le_projection_mass {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (simple : ∀ i, (template i).Nodup)
    (select : Fin m → Fin (terminalRefinementVertexBudget (erasePieceIncidences template deleted) embed))
    (inverse : Function.RightInverse select
      (rankedTerminalProjection (erasePieceIncidences template deleted) embed)) :
    let kept := erasePieceIncidences template deleted
    (∑ i, (projectSectionRows (supportTemplateRows kept (rankedTerminalEmbedding kept embed))
      (rankedTerminalProjection kept embed) select i).length)≤
      rankedSectionProjectionMass template deleted embed := by
  apply projectSectionRows_mass_le_maximum _ _ _ inverse
  intro i
  exact ((erasePieceIncidences_sublist template deleted _).nodup
    (simple (finProdFinEquiv.symm i).2)).map
    ((rankedTerminalEmbedding (erasePieceIncidences template deleted) embed)
      (finProdFinEquiv.symm i).1).injective

/-- One safe section attains the exact projection mass and satisfies the
weighted, original-degree, surviving-degree and uniform half-degree bounds. -/
theorem exists_halfSix_ranked_section_repair_attaining_projection_mass {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let localKept := erasePieceIncidences template deleted
    let paths := supportTemplateRows template embed
    let copies := terminalRefinementCopiesAt localKept embed
    ∃ repaired : Fin (n*t) → List (Fin m),
      (∀ i, (repaired i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
        y∈repaired i → y∈repaired j → x=y) ∧
      HalfSixIntervalTrianglesSafe repaired ∧
      (∑ i, (repaired i).length)=rankedSectionProjectionMass template deleted embed ∧
      (n*(∑ j, (localKept j).length)≤
        ∑ v, copies v *
          (occurrences (fun i => (repaired i).toFinset) v).card) ∧
      (n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
        projectSectionLossCharge copies (fun v => (occurrences (fun i => (paths i).toFinset) v).card)) ∧
      (n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
        rankedSectionRetainedLossCharge template deleted embed) ∧
      (∀ D, (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤D) →
        n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
          (D/2)*(terminalRefinementVertexBudget localKept embed-m)) ∧
      ∃ select : Fin m → Fin (terminalRefinementVertexBudget localKept embed),
        Function.RightInverse select (rankedTerminalProjection localKept embed) ∧
        repaired=projectSectionRows (supportTemplateRows localKept (rankedTerminalEmbedding localKept embed))
          (rankedTerminalProjection localKept embed) select := by
  let localKept := erasePieceIncidences template deleted
  let refined := rankedTerminalEmbedding localKept embed
  let proj := rankedTerminalProjection localKept embed
  let origPaths := supportTemplateRows template embed
  let liftedPaths := supportTemplateRows template refined
  let liftedMask := supportTemplateMask deleted refined
  let kept := erasePieceIncidences liftedPaths liftedMask
  have localSimple (i : Fin (n*t)) : (liftedPaths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (refined (finProdFinEquiv.symm i).1).injective
  have origSimple (i : Fin (n*t)) : (origPaths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have sub (i : Fin (n*t)) : (kept i).Sublist (liftedPaths i) := erasePieceIncidences_sublist _ _ _
  have keptSimple (i : Fin (n*t)) : (kept i).Nodup := (sub i).nodup (localSimple i)
  have projects (i : Fin (n*t)) : (liftedPaths i).map proj=origPaths i :=
    rankedProjection_supportTemplateRows localKept template embed i
  have onAll : Function.Surjective proj := rankedTerminalProjection_surjective localKept embed
  have lifts := halfSixJointIncidenceCover_supportTemplateRows_ranked template deleted embed supports simple cover
    covered girth
  obtain ⟨unique,safe⟩ := halfSixJointIncidenceCover_erased_properties liftedPaths localSimple liftedMask lifts
  obtain ⟨select,inverse,outSimple,total,pointwise,maximal⟩ :=
    exists_projectSectionRows_with_fiber_bounds kept keptSimple proj onAll
  obtain ⟨restricted,stillUnique,stillSafe⟩ := projectSectionRows_properties origPaths liftedPaths kept proj select
    inverse projects origSimple sub (fun {i j x y} => @unique i j x y) safe
  have keptEq : kept=supportTemplateRows localKept refined :=
    erasePieceIncidences_supportTemplateRows template deleted refined
  have originalMass : (∑ i, (kept i).length)=n*(∑ j, (localKept j).length) := by
    rw [keptEq,SourceAudit.supportTemplateRows_length_sum]
  let out := projectSectionRows kept proj select
  let weight (w : Fin (terminalRefinementVertexBudget localKept embed)) :=
    (occurrences (fun i => (kept i).toFinset) w).card
  let fiber (v : Fin m) := univ.filter fun w => proj w=v
  let copies := terminalRefinementCopiesAt localKept embed
  let degree (v : Fin m) := (occurrences (fun i => (origPaths i).toFinset) v).card
  have count (v : Fin m) : (fiber v).card=copies v :=
    rankedTerminalProjection_card_fiber localKept embed v
  have positive (v : Fin m) : 0<copies v := by
    obtain ⟨w,hw⟩ := onAll v
    rw [← count]
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have weighted := total.symm.le.trans (sum_le_sum fun v _ => pointwise v)
  have exactTotal : (∑ v, ∑ w ∈ fiber v, weight w)=n*(∑ j, (localKept j).length) :=
    total.trans originalMass
  have outMass : (∑ v, (occurrences (fun i => (out i).toFinset) v).card)=(∑ i, (out i).length) := by
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (outSimple i)
  let keptDegree (v : Fin m) :=
    (occurrences (fun i => (supportTemplateRows localKept embed i).toFinset) v).card
  have exactKeptDegree (v : Fin m) : (∑ w ∈ fiber v, weight w)=keptDegree v := by
    change (∑ w ∈ fiber v, (occurrences (fun i => (kept i).toFinset) w).card)=keptDegree v
    rw [keptEq]
    exact rankedRetainedFiberDegree_eq template deleted embed simple v
  have selected : n*(∑ j, (localKept j).length)≤(∑ i, (out i).length)+
      projectSectionLossCharge copies keptDegree := by
    rw [← exactTotal,← outMass,projectSectionLossCharge,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    apply fiber_loss_le_proportional_charge (positive v)
    · rw [← count]
      exact pointwise v
    · exact (exactKeptDegree v).le
  have proportional : n*(∑ j, (localKept j).length)≤(∑ i, (out i).length)+
      projectSectionLossCharge copies degree :=
    selected.trans (Nat.add_le_add_left (rankedSectionRetainedLossCharge_le template deleted embed) _)
  have optimal : (∑ i, (out i).length)=rankedSectionProjectionMass template deleted embed := by
    rw [← outMass,rankedSectionProjectionMass,← keptEq,projectSectionMaximumMass]
    apply sum_congr rfl
    intro v _
    exact (projectSectionRows_degree kept proj select inverse v).trans (maximal v)
  refine ⟨out,restricted,stillUnique,stillSafe,optimal,?_,proportional,selected,?_,select,inverse,?_⟩
  · rw [originalMass] at weighted
    simpa only [proj,rankedTerminalProjection_card_fiber] using weighted
  · intro D cap
    have bound := proportional_loss_le_half_degree_times_extra copies degree D positive cap
    rw [Fintype.card_fin] at bound
    exact proportional.trans (Nat.add_le_add_left bound _)
  · change projectSectionRows kept proj select=_
    rw [keptEq]


/-- The same mass-maximizing section gives the earlier retained-loss guarantees. -/
theorem exists_halfSix_ranked_section_repair_with_retained_loss {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let localKept := erasePieceIncidences template deleted
    let paths := supportTemplateRows template embed
    let copies := terminalRefinementCopiesAt localKept embed
    ∃ repaired : Fin (n*t) → List (Fin m),
      (∀ i, (repaired i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
        y∈repaired i → y∈repaired j → x=y) ∧
      HalfSixIntervalTrianglesSafe repaired ∧
      (n*(∑ j, (localKept j).length)≤
        ∑ v, copies v *
          (occurrences (fun i => (repaired i).toFinset) v).card) ∧
      (n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
        projectSectionLossCharge copies (fun v => (occurrences (fun i => (paths i).toFinset) v).card)) ∧
      (n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
        rankedSectionRetainedLossCharge template deleted embed) ∧
      (∀ D, (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤D) →
        n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
          (D/2)*(terminalRefinementVertexBudget localKept embed-m)) := by
  obtain ⟨repaired,sub,unique,safe,_,weighted,original,retained,uniform,_⟩ :=
    exists_halfSix_ranked_section_repair_attaining_projection_mass
      template deleted embed supports simple cover covered girth
  exact ⟨repaired,sub,unique,safe,weighted,original,retained,uniform⟩

/-- A ranked joint repair has a section inside the original budgets
satisfying the weighted, per-vertex and uniform half-degree loss bounds. -/
theorem exists_halfSix_ranked_section_repair_with_proportional_loss {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let localKept := erasePieceIncidences template deleted
    let paths := supportTemplateRows template embed
    let copies := terminalRefinementCopiesAt localKept embed
    ∃ repaired : Fin (n*t) → List (Fin m),
      (∀ i, (repaired i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
        y∈repaired i → y∈repaired j → x=y) ∧
      HalfSixIntervalTrianglesSafe repaired ∧
      (n*(∑ j, (localKept j).length)≤
        ∑ v, copies v *
          (occurrences (fun i => (repaired i).toFinset) v).card) ∧
      (n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
        projectSectionLossCharge copies (fun v => (occurrences (fun i => (paths i).toFinset) v).card)) ∧
      (∀ D, (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤D) →
        n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
          (D/2)*(terminalRefinementVertexBudget localKept embed-m)) := by
  obtain ⟨repaired,sub,unique,safe,weighted,original,_,uniform⟩ :=
    exists_halfSix_ranked_section_repair_with_retained_loss template deleted embed supports simple cover covered girth
  exact ⟨repaired,sub,unique,safe,weighted,original,uniform⟩

/-- Use the ranked joint repair and retain one refined label per
original vertex to return to the original vertex and row budgets.
The same selection satisfies the weighted and additive bounds. -/
theorem exists_halfSix_ranked_section_repair_with_loss_bounds {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let localKept := erasePieceIncidences template deleted
    ∃ repaired : Fin (n*t) → List (Fin m),
      (∀ i, (repaired i).Sublist (supportTemplateRows template embed i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
        y∈repaired i → y∈repaired j → x=y) ∧
      HalfSixIntervalTrianglesSafe repaired ∧
      (n*(∑ j, (localKept j).length)≤
        ∑ v, terminalRefinementCopiesAt localKept embed v *
          (occurrences (fun i => (repaired i).toFinset) v).card) ∧
      (∀ D, (∀ v, (occurrences (fun i => (supportTemplateRows template embed i).toFinset) v).card≤D) →
        n*(∑ j, (localKept j).length)≤(∑ i, (repaired i).length)+
          D*(terminalRefinementVertexBudget localKept embed-m)) := by
  obtain ⟨repaired,sub,unique,safe,weighted,_,halfBound⟩ :=
    exists_halfSix_ranked_section_repair_with_proportional_loss template deleted embed supports simple cover covered girth
  refine ⟨repaired,sub,unique,safe,weighted,fun D cap => (halfBound D cap).trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_le_self D 2)) _


/-- Use the ranked joint repair and retain one refined label per
original vertex to return to the original vertex and row budgets. -/
theorem exists_halfSix_ranked_section_repair {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let localKept := erasePieceIncidences template deleted
    ∃ repaired : Fin (n*t) → List (Fin m),
      (∀ i, (repaired i).Sublist (supportTemplateRows template embed i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
        y∈repaired i → y∈repaired j → x=y) ∧
      HalfSixIntervalTrianglesSafe repaired ∧
      n*(∑ j, (localKept j).length)≤
        ∑ v, terminalRefinementCopiesAt localKept embed v *
          (occurrences (fun i => (repaired i).toFinset) v).card := by
  obtain ⟨repaired,sub,unique,safe,weighted,_⟩ :=
    exists_halfSix_ranked_section_repair_with_loss_bounds template deleted embed supports simple cover covered girth
  exact ⟨repaired,sub,unique,safe,weighted⟩

/-- A bounded projection fiber costs its size in the retention factor
while the output still fits the original budgets. -/
theorem regularization_list_output_average_half_six_of_ranked_section {n t u m r d : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t)
    (dense : m≤n*(∑ j, (template j).length)) (long : n*t≤n*(∑ j, (template j).length))
    (retained : n*(∑ j, (template j).length)≤r*(n*(∑ j, (erasePieceIncidences template deleted j).length)))
    (fibers : ∀ v, terminalRefinementCopiesAt (erasePieceIncidences template deleted) embed v≤d) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*(r*d))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧
      listOutputAverageCaps clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨kept,sub,unique,safe,large⟩ :=
    exists_halfSix_ranked_section_repair template deleted embed supports simple cover covered girth
  have simpleKept (i : Fin (n*t)) : (kept i).Nodup := (sub i).nodup (origSimple i)
  have repairMass : n*(∑ j, (erasePieceIncidences template deleted j).length)≤d*(∑ i, (kept i).length) :=
    projectSectionRows_mass_floor kept simpleKept _ large fibers
  have enough : (∑ i, (paths i).length)≤(r*d)*(∑ i, (kept i).length) := by
    rw [Mval,Nat.mul_assoc]
    exact retained.trans (Nat.mul_le_mul_left _ repairMass)
  have cleaned := regularization_list_output_average_half_six_of_triangle_interval_repair paths kept origSimple free sub
    (fun {a b x y} => @unique a b x y) safe hn hp (Mval.symm ▸ dense) (Mval.symm ▸ long) enough
  rw [Mval] at cleaned
  exact cleaned

private theorem regularization_list_frozen_half_six_of_section_floor {m p M L : ℕ}
    (paths kept : Fin p → List (Fin m)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ ⦃i j x y⦄, i≠j → x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (safe : HalfSixIntervalTrianglesSafe kept)
    (hn : 0<m) (hp : 0<p) (dense : m≤M) (long : p≤M)
    (lower : L≤∑ i, (kept i).length) (upper : (∑ i, (paths i).length)≤M)
    (room : (frozenLowerPeelCharge m p M:ℝ) < (L:ℝ) -
      (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/p)*p:ℕ):ℝ))) :
    ∃ v≤m, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m p M clean := by
  have simpleKept (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptUpper : (∑ i, (kept i).length)≤M :=
    (sum_le_sum (fun i _ => (sub i).length_le)).trans upper
  have admissible : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have splitSafe := listRegularizedPaths_halfFree_six_of_triangle_intervals simpleKept admissible
    (fun {a b x y} => @unique a b x y) safe (4*M/m) (4*M/p)
  exact regularization_list_frozen_after_positive_exact_width_charge (half := true) kept simpleKept splitSafe
    hn hp dense long (by simp) (by simp) keptUpper
    (rounded_width_charge_lt_of_mass_floor hn hp dense long lower keptUpper room)

/-- With a positive width margin after returning to the original
labels, keep the original-average caps and at least one eighth of the mass. -/
theorem regularization_list_frozen_half_six_of_ranked_section {n t u m d L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t)
    (dense : m≤n*(∑ j, (template j).length)) (long : n*t≤n*(∑ j, (template j).length))
    (dPos : 0<d) (fibers : ∀ v, terminalRefinementCopiesAt (erasePieceIncidences template deleted) embed v≤d)
    (floor : d*L≤n*(∑ j, (erasePieceIncidences template deleted j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let M := n*(∑ j, (template j).length)
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=M := SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨kept,sub,unique,safe,large⟩ :=
    exists_halfSix_ranked_section_repair template deleted embed supports simple cover covered girth
  have simpleKept (i : Fin (n*t)) : (kept i).Nodup := (sub i).nodup (origSimple i)
  have repairMass : n*(∑ j, (erasePieceIncidences template deleted j).length)≤d*(∑ i, (kept i).length) :=
    projectSectionRows_mass_floor kept simpleKept _ large fibers
  have lower : L≤∑ i, (kept i).length := Nat.le_of_mul_le_mul_left (floor.trans repairMass) dPos
  exact regularization_list_frozen_half_six_of_section_floor paths kept origSimple free sub
    (fun {i j x y} => @unique i j x y) safe hn hp dense long lower Mval.le room

/-- The projection repair also yields distinct nonempty rows at the
output averages, with retention factor `7056*r*d`. -/
theorem regularization_literal_output_average_half_six_of_ranked_section {n t u m r d : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (distinct : Function.Injective (supportTemplateRows template embed))
    (nonempty : ∀ i, supportTemplateRows template embed i≠[])
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t) (dense : m≤n*(∑ j, (template j).length))
    (retained : n*(∑ j, (template j).length)≤r*(n*(∑ j, (erasePieceIncidences template deleted j).length)))
    (fibers : ∀ v, terminalRefinementCopiesAt (erasePieceIncidences template deleted) embed v≤d) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*(r*d))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty',simple',allowed,mass,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := 392*(r*d)) paths distinct nonempty origSimple free (by decide) hn hp (Mval.symm ▸ dense)
      (fun long => Mval.symm ▸ regularization_list_output_average_half_six_of_ranked_section
        template deleted embed supports simple cover covered girth free hn hp dense (Mval ▸ long) retained fibers)
  rw [Mval,← Nat.mul_assoc 18 392] at mass
  rw [Mval] at upper
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty' i,simple' i⟩,allowed,mass,upper,caps⟩

/-- The original-average projected witness can also be chosen with
distinct nonempty rows. -/
theorem regularization_literal_frozen_half_six_of_ranked_section {n t u m d L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (distinct : Function.Injective (supportTemplateRows template embed))
    (nonempty : ∀ i, supportTemplateRows template embed i≠[])
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t) (dense : m≤n*(∑ j, (template j).length))
    (dPos : 0<d) (fibers : ∀ v, terminalRefinementCopiesAt (erasePieceIncidences template deleted) embed v≤d)
    (floor : d*L≤n*(∑ j, (erasePieceIncidences template deleted j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty',simple',allowed,mass,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct nonempty origSimple free (by decide) hn hp (Mval.symm ▸ dense) (by decide)
      (fun long => Mval.symm ▸ regularization_list_frozen_half_six_of_ranked_section
        template deleted embed supports simple cover covered girth free hn hp dense (Mval ▸ long) dPos fibers floor room)
  rw [Mval] at mass upper caps
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty' i,simple' i⟩,allowed,mass,upper,caps⟩
/-- If the per-vertex projection charge leaves enough mass for the
width test, retain the original caps and at least one eighth of the mass. -/
theorem regularization_list_frozen_half_six_of_ranked_section_proportional {n t u m L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t)
    (dense : m≤n*(∑ j, (template j).length)) (long : n*t≤n*(∑ j, (template j).length))
    (floor : L+rankedSectionLossCharge template deleted embed≤
      n*(∑ j, (erasePieceIncidences template deleted j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let M := n*(∑ j, (template j).length)
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=M := SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨kept,sub,unique,safe,_,proportional,_⟩ :=
    exists_halfSix_ranked_section_repair_with_proportional_loss template deleted embed supports simple cover covered girth
  have lower : L≤∑ i, (kept i).length :=
    Nat.le_of_add_le_add_right (floor.trans proportional)
  exact regularization_list_frozen_half_six_of_section_floor paths kept origSimple free sub
    (fun {i j x y} => @unique i j x y) safe hn hp dense long lower Mval.le room

/-- When the additive projection charge leaves a sufficient mass floor,
the original budgets still give an original-average witness. -/
theorem regularization_list_frozen_half_six_of_ranked_section_additive {n t u m D L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t)
    (dense : m≤n*(∑ j, (template j).length)) (long : n*t≤n*(∑ j, (template j).length))
    (degree : ∀ v, (occurrences (fun i => (supportTemplateRows template embed i).toFinset) v).card≤D)
    (floor : let localKept := erasePieceIncidences template deleted
      L+D*(terminalRefinementVertexBudget localKept embed-m)≤n*(∑ j, (localKept j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let M := n*(∑ j, (template j).length)
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=M := SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨kept,sub,unique,safe,_,additive⟩ :=
    exists_halfSix_ranked_section_repair_with_loss_bounds template deleted embed supports simple cover covered girth
  have lower : L≤∑ i, (kept i).length :=
    Nat.le_of_add_le_add_right (floor.trans (additive D degree))
  exact regularization_list_frozen_half_six_of_section_floor paths kept origSimple free sub
    (fun {i j x y} => @unique i j x y) safe hn hp dense long lower Mval.le room

/-- The additive original-average witness can also be chosen with
distinct nonempty rows. -/
theorem regularization_literal_frozen_half_six_of_ranked_section_additive {n t u m D L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (distinct : Function.Injective (supportTemplateRows template embed))
    (nonempty : ∀ i, supportTemplateRows template embed i≠[])
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t) (dense : m≤n*(∑ j, (template j).length))
    (degree : ∀ v, (occurrences (fun i => (supportTemplateRows template embed i).toFinset) v).card≤D)
    (floor : let localKept := erasePieceIncidences template deleted
      L+D*(terminalRefinementVertexBudget localKept embed-m)≤n*(∑ j, (localKept j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty',simple',allowed,mass,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct nonempty origSimple free (by decide) hn hp (Mval.symm ▸ dense) (by decide)
      (fun long => Mval.symm ▸ regularization_list_frozen_half_six_of_ranked_section_additive
        template deleted embed supports simple cover covered girth free hn hp dense (Mval ▸ long) degree floor room)
  rw [Mval] at mass upper caps
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty' i,simple' i⟩,allowed,mass,upper,caps⟩

/-- The per-vertex charge also gives a witness with distinct nonempty
rows under the original-average caps. -/
theorem regularization_literal_frozen_half_six_of_ranked_section_proportional {n t u m L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (distinct : Function.Injective (supportTemplateRows template embed))
    (nonempty : ∀ i, supportTemplateRows template embed i≠[])
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t) (dense : m≤n*(∑ j, (template j).length))
    (floor : L+rankedSectionLossCharge template deleted embed≤
      n*(∑ j, (erasePieceIncidences template deleted j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty',simple',allowed,mass,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct nonempty origSimple free (by decide) hn hp (Mval.symm ▸ dense) (by decide)
      (fun long => Mval.symm ▸ regularization_list_frozen_half_six_of_ranked_section_proportional
        template deleted embed supports simple cover covered girth free hn hp dense (Mval ▸ long) floor room)
  rw [Mval] at mass upper caps
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty' i,simple' i⟩,allowed,mass,upper,caps⟩

/-- If the mass remaining after the surviving-degree charge pays the
original width and peeling costs, a half-six witness retains one eighth
of the original mass under the original caps. -/
theorem regularization_list_frozen_half_six_of_ranked_section_retained_charge {n t u m L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t)
    (dense : m≤n*(∑ j, (template j).length)) (long : n*t≤n*(∑ j, (template j).length))
    (floor : L+rankedSectionRetainedLossCharge template deleted embed≤
      n*(∑ j, (erasePieceIncidences template deleted j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let M := n*(∑ j, (template j).length)
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=M := SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨kept,sub,unique,safe,_,_,retained,_⟩ :=
    exists_halfSix_ranked_section_repair_with_retained_loss template deleted embed supports simple cover covered girth
  have lower : L≤∑ i, (kept i).length :=
    Nat.le_of_add_le_add_right (floor.trans retained)
  exact regularization_list_frozen_half_six_of_section_floor paths kept origSimple free sub
    (fun {i j x y} => @unique i j x y) safe hn hp dense long lower Mval.le room

/-- The surviving-degree charge also yields distinct nonempty output rows
with the original-average caps. -/
theorem regularization_literal_frozen_half_six_of_ranked_section_retained_charge {n t u m L : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (distinct : Function.Injective (supportTemplateRows template embed))
    (nonempty : ∀ i, supportTemplateRows template embed i≠[])
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t) (dense : m≤n*(∑ j, (template j).length))
    (floor : L+rankedSectionRetainedLossCharge template deleted embed≤
      n*(∑ j, (erasePieceIncidences template deleted j).length))
    (room : let M := n*(∑ j, (template j).length)
      (frozenLowerPeelCharge m (n*t) M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/m)*m:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/(n*t))*(n*t):ℕ):ℝ))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps m (n*t) M clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty',simple',allowed,mass,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct nonempty origSimple free (by decide) hn hp (Mval.symm ▸ dense) (by decide)
      (fun long => Mval.symm ▸ regularization_list_frozen_half_six_of_ranked_section_retained_charge
        template deleted embed supports simple cover covered girth free hn hp dense (Mval ▸ long) floor room)
  rw [Mval] at mass upper caps
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty' i,simple' i⟩,allowed,mass,upper,caps⟩

/-- The surviving-degree charge supplies an output-average witness
when the available mass after projection retains a fraction `1/r`. -/
theorem regularization_list_output_average_half_six_of_ranked_section_retained_charge {n t u m r : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t)
    (dense : m≤n*(∑ j, (template j).length)) (long : n*t≤n*(∑ j, (template j).length))
    (retained : n*(∑ j, (template j).length)+r*rankedSectionRetainedLossCharge template deleted embed≤
      r*(n*(∑ j, (erasePieceIncidences template deleted j).length))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧
      listOutputAverageCaps clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨kept,sub,unique,safe,_,_,charge,_⟩ :=
    exists_halfSix_ranked_section_repair_with_retained_loss template deleted embed supports simple cover covered girth
  have enough : (∑ i, (paths i).length)≤r*(∑ i, (kept i).length) := by
    rw [Mval]
    have paid := Nat.mul_le_mul_left r charge
    rw [Nat.mul_add] at paid
    exact Nat.le_of_add_le_add_right (retained.trans paid)
  have cleaned := regularization_list_output_average_half_six_of_triangle_interval_repair paths kept origSimple free sub
    (fun {a b x y} => @unique a b x y) safe hn hp (Mval.symm ▸ dense) (Mval.symm ▸ long) enough
  rw [Mval] at cleaned
  exact cleaned

/-- Distinct nonempty input rows yield distinct nonempty output rows
under the surviving-degree charge, with the usual factor of eighteen. -/
theorem regularization_literal_output_average_half_six_of_ranked_section_retained_charge {n t u m r : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (distinct : Function.Injective (supportTemplateRows template embed))
    (nonempty : ∀ i, supportTemplateRows template embed i≠[])
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (free : HalfBridgeFree (Before (supportTemplateRows template embed)) 6)
    (hn : 0<m) (hp : 0<n*t) (dense : m≤n*(∑ j, (template j).length))
    (retained : n*(∑ j, (template j).length)+r*rankedSectionRetainedLossCharge template deleted embed≤
      r*(n*(∑ j, (erasePieceIncidences template deleted j).length))) :
    let M := n*(∑ j, (template j).length)
    ∃ v≤m, ∃ q≤n*t, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let paths := supportTemplateRows template embed
  have origSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have Mval : (∑ i, (paths i).length)=n*(∑ j, (template j).length) :=
    SourceAudit.supportTemplateRows_length_sum template embed
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty',simple',allowed,mass,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := 392*r) paths distinct nonempty origSimple free (by decide) hn hp (Mval.symm ▸ dense)
      (fun long => Mval.symm ▸ regularization_list_output_average_half_six_of_ranked_section_retained_charge
        template deleted embed supports simple cover covered girth free hn hp dense (Mval ▸ long) retained)
  rw [Mval,← Nat.mul_assoc 18 392] at mass
  rw [Mval] at upper
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty' i,simple' i⟩,allowed,mass,upper,caps⟩

/-- When only one owner uses a refined label, its degree is that owner's local degree. -/
theorem supportTemplateRows_degree_of_exclusive_owner {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (g : Fin n) (x : Fin u)
    (exclusive : ∀ h y, embed h y=embed g x → h=g) :
    (occurrences (fun i => (supportTemplateRows template embed i).toFinset) (embed g x)).card=
      (occurrences (fun i => (template i).toFinset) x).card := by
  let row : Fin t ↪ Fin (n*t) :=
    ⟨fun j => finProdFinEquiv (g,j), fun j k h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have eq : occurrences (fun i => (supportTemplateRows template embed i).toFinset) (embed g x)=
      (occurrences (fun i => (template i).toFinset) x).map row := by
    ext i
    simp only [mem_occurrences,List.mem_toFinset,mem_map]
    constructor
    · intro present
      let pair := finProdFinEquiv.symm i
      change embed g x ∈ (template pair.2).map (embed pair.1) at present
      obtain ⟨y,on,same⟩ := List.mem_map.mp present
      have owner := exclusive pair.1 y same
      have localEq : y=x := (embed g).injective (by simpa only [owner] using same)
      refine ⟨pair.2,localEq ▸ on,?_⟩
      change finProdFinEquiv (g,pair.2)=i
      rw [← owner]
      exact finProdFinEquiv.apply_symm_apply i
    · rintro ⟨j,on,rfl⟩
      change embed g x ∈ (template (finProdFinEquiv.symm (finProdFinEquiv (g,j))).2).map
        (embed (finProdFinEquiv.symm (finProdFinEquiv (g,j))).1)
      rw [Equiv.symm_apply_apply]
      exact List.mem_map.mpr ⟨x,on,rfl⟩
  rw [eq,card_map]

/-- Every term of the exact projection score is at most the total surviving degree at that vertex. -/
theorem rankedSectionProjectionMass_le_kept_mass {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (simple : ∀ i, (template i).Nodup) :
    rankedSectionProjectionMass template deleted embed≤
      n*(∑ j, (erasePieceIncidences template deleted j).length) := by
  let kept := erasePieceIncidences template deleted
  let paths := supportTemplateRows kept embed
  let weight (w : Fin (terminalRefinementVertexBudget kept embed)) :=
    (occurrences (fun i => (supportTemplateRows kept (rankedTerminalEmbedding kept embed) i).toFinset) w).card
  let fiber (v : Fin m) := univ.filter fun w => rankedTerminalProjection kept embed w=v
  have nodup (i : Fin (n*t)) : (paths i).Nodup :=
    ((erasePieceIncidences_sublist template deleted _).nodup
      (simple (finProdFinEquiv.symm i).2)).map (embed (finProdFinEquiv.symm i).1).injective
  have sumDegree : (∑ v, (occurrences (fun i => (paths i).toFinset) v).card)=
      n*(∑ j, (kept j).length) := by
    rw [sum_occurrences,← SourceAudit.supportTemplateRows_length_sum kept embed]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (nodup i)
  change (∑ v, (fiber v).sup weight)≤_
  rw [← sumDegree]
  apply sum_le_sum
  intro v _
  rw [← rankedRetainedFiberDegree_eq template deleted embed simple v]
  apply Finset.sup_le_iff.mpr
  intro w member
  exact single_le_sum (fun _ _ => Nat.zero_le _) member


/-- If all but one projection fiber are singletons, the only mass lost by an
optimal section is the smaller of the two degrees in the exceptional fiber. -/
theorem projectSectionMaximumMass_add_min_of_one_double {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (project : W → V) (v : V) (a b : W) (distinct : a ≠ b)
    (double : univ.filter (fun w => project w=v)={a,b})
    (other : ∀ u ≠ v, (univ.filter (fun w => project w=u)).card=1)
    (simple : ∀ i, (kept i).Nodup) :
    let weight (w : W) := (occurrences (fun i => (kept i).toFinset) w).card
    projectSectionMaximumMass kept project+min (weight a) (weight b)=∑ i, (kept i).length := by
  let weight (w : W) := (occurrences (fun i => (kept i).toFinset) w).card
  let fiber (u : V) := univ.filter fun w => project w=u
  let best (u : V) := (fiber u).sup weight
  let total (u : V) := ∑ w ∈ fiber u, weight w
  have loss : best v+min (weight a) (weight b)=total v := by
    dsimp only [best,total,fiber]
    rw [double,sup_insert,sup_singleton,sum_insert (by simpa using distinct),sum_singleton]
    change max (weight a) (weight b)+min (weight a) (weight b)=weight a+weight b
    omega
  have same (u : V) (different : u ≠ v) : best u=total u := by
    obtain ⟨w,one⟩ := card_eq_one.mp (other u different)
    change fiber u={w} at one
    simp [best,total,one]
  have totalMass : (∑ u, total u)=∑ i, (kept i).length := by
    calc
      _ = ∑ w, weight w := sum_fiberwise_of_maps_to (g := project) (fun _ _ => mem_univ _) _
      _ = _ := by
        dsimp only [weight]
        rw [sum_occurrences]
        exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  change (∑ u, best u)+min (weight a) (weight b)=_
  rw [← totalMass,← sum_erase_add univ best (mem_univ v),← sum_erase_add univ total (mem_univ v),
    Nat.add_assoc,loss]
  exact congrArg (·+total v) (sum_congr rfl fun u mem => same u (mem_erase.mp mem).1)


/-- No terminal conflict means every fiber has one label, so a ranked
section retains every masked incidence. -/
theorem rankedSectionProjectionMass_eq_kept_mass_of_no_collision {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (simple : ∀ i, (template i).Nodup)
    (collision : terminalCollisionLabels (erasePieceIncidences template deleted) embed=∅) :
    rankedSectionProjectionMass template deleted embed=
      n*(∑ j, (erasePieceIncidences template deleted j).length) := by
  classical
  let kept := erasePieceIncidences template deleted
  let paths := supportTemplateRows kept embed
  let weight (w : Fin (terminalRefinementVertexBudget kept embed)) :=
    (occurrences (fun i => (supportTemplateRows kept (rankedTerminalEmbedding kept embed) i).toFinset) w).card
  let fiber (v : Fin m) := univ.filter fun w => rankedTerminalProjection kept embed w=v
  have nodup (i : Fin (n*t)) : (paths i).Nodup :=
    ((erasePieceIncidences_sublist template deleted _).nodup
      (simple (finProdFinEquiv.symm i).2)).map (embed (finProdFinEquiv.symm i).1).injective
  change (∑ v, (fiber v).sup weight)=n*(∑ j, (kept j).length)
  rw [← SourceAudit.supportTemplateRows_length_sum kept embed]
  calc
    _ = ∑ v, (occurrences (fun i => (paths i).toFinset) v).card := by
      apply sum_congr rfl
      intro v _
      have one : (fiber v).card=1 := by
        change (univ.filter fun w => rankedTerminalProjection kept embed w=v).card=1
        rw [rankedTerminalProjection_card_fiber]
        unfold terminalRefinementCopiesAt terminalOwnerCopies
        split
        · rename_i conflict
          obtain ⟨early,late,step,⟨cycle,reversed,atRoot⟩,bridge,atTerminal⟩ := conflict
          have member : v∈terminalCollisionLabels kept embed :=
            mem_filter.mpr ⟨mem_univ _,early,late,step,bridge,cycle,reversed,atTerminal,atRoot⟩
          rw [show terminalCollisionLabels kept embed=∅ from collision] at member
          exact (notMem_empty v member).elim
        · rfl
      obtain ⟨w,singleton⟩ := card_eq_one.mp one
      rw [← rankedRetainedFiberDegree_eq template deleted embed simple v]
      change (fiber v).sup weight=∑ w ∈ fiber v, weight w
      simp [singleton]
    _ = _ := by
      rw [sum_occurrences]
      exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (nodup i)

/-- On simple rows a section attaining the maximum is obtained by selecting
a maximum-degree label independently in each nonempty projection fiber. -/
theorem exists_projectSectionRows_attaining_maximum {I V W : Type*}
    [Fintype I] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (kept : I → List W) (simple : ∀ i, (kept i).Nodup)
    (project : W → V) (onto : Function.Surjective project) :
    ∃ select : V → W, Function.RightInverse select project ∧
      (∑ i, (projectSectionRows kept project select i).length)=projectSectionMaximumMass kept project := by
  obtain ⟨select,inverse,simpleOut,_,_,maximal⟩ :=
    exists_projectSectionRows_with_fiber_bounds kept simple project onto
  let out := projectSectionRows kept project select
  have mass : (∑ v, (occurrences (fun i => (out i).toFinset) v).card)=∑ i, (out i).length := by
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simpleOut i)
  refine ⟨select,inverse,?_⟩
  change (∑ i, (out i).length)=projectSectionMaximumMass kept project
  rw [← mass,projectSectionMaximumMass]
  exact sum_congr rfl fun v _ =>
    (projectSectionRows_degree kept project select inverse v).trans (maximal v)

private theorem exists_projected_relabeling_repair_attaining_maximum {I V W : Type*} {n : ℕ}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] [Fintype I] [Fintype V] [Fintype W]
    (paths kept : I → List V) (owner : I → Fin n) (label : Fin n → V → W)
    (project : W → V) (projects : ∀ g v, project (label g v)=v) (onto : Function.Surjective project)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ ⦃i j x y⦄, i≠j → x∈(kept i).map (label (owner i)) →
      x∈(kept j).map (label (owner j)) → y∈(kept i).map (label (owner i)) →
      y∈(kept j).map (label (owner j)) → x=y)
    (safe : HalfSixIntervalTrianglesSafe (fun i => (kept i).map (label (owner i)))) :
    let refined (i : I) := (kept i).map (label (owner i))
    ∃ select : V → W, Function.RightInverse select project ∧
      let clean := projectSectionRows refined project select
      (∀ i, (clean i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈clean i → x∈clean j → y∈clean i → y∈clean j → x=y) ∧
      HalfSixIntervalTrianglesSafe clean ∧
      (∑ i, (clean i).length)=projectSectionMaximumMass refined project := by
  let refined (i : I) := (kept i).map (label (owner i))
  let originalRefined (i : I) := (paths i).map (label (owner i))
  have inj (g : Fin n) : Function.Injective (label g) :=
    (show Function.LeftInverse project (label g) from projects g).injective
  have refinedSimple (i : I) : (refined i).Nodup :=
    ((sub i).nodup (simple i)).map (inj (owner i))
  have refinedSub (i : I) : (refined i).Sublist (originalRefined i) := (sub i).map (label (owner i))
  have maps (i : I) : (originalRefined i).map project=paths i := by
    rw [List.map_map,show project ∘ label (owner i)=id from funext (projects (owner i))]
    simp
  obtain ⟨select,inverse,mass⟩ := exists_projectSectionRows_attaining_maximum refined refinedSimple project onto
  obtain ⟨restricted,uniq,safety⟩ := projectSectionRows_properties
    paths originalRefined refined project select inverse maps simple refinedSub (fun {i j x y} => @unique i j x y) safe
  exact ⟨select,inverse,restricted,uniq,safety,mass⟩

/-- For owner-ordered supports with independently repaired local rows,
the exact optimal ranked section lies within the original row and
vertex budgets and satisfies the joint safety conditions. -/
theorem exists_ownerRankedSection_repair_attaining_maximum {I V : Type*} {n : ℕ}
    [LinearOrder I] [DecidableEq V] [Fintype I] [Fintype V]
    (paths kept : I → List V) (owner : I → Fin n) (ordered : Monotone owner) (supports : Fin n → List V)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (localUnique : ∀ ⦃i j x y⦄, owner i=owner j → i≠j →
      x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (localSafe : ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : I // owner i=g} => kept i.val)) :
    let refined (i : I) := (kept i).map (ownerRankedEmbedding kept owner (owner i))
    ∃ select : V → OwnerRefinedVertex kept owner, Function.RightInverse select Sigma.fst ∧
      let clean := projectSectionRows refined Sigma.fst select
      (∀ i, (clean i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈clean i → x∈clean j → y∈clean i → y∈clean j → x=y) ∧
      HalfSixIntervalTrianglesSafe clean ∧
      (∑ i, (clean i).length)=projectSectionMaximumMass refined Sigma.fst := by
  have keptSimple (i : I) : (kept i).Nodup := (sub i).nodup (simple i)
  obtain ⟨unique,safe⟩ := ownerRankedRows_repair kept owner ordered supports keptSimple
    (fun {i _} h => on ((sub i).subset h)) girth (fun {i j x y} => @localUnique i j x y) localSafe
  exact exists_projected_relabeling_repair_attaining_maximum paths kept owner
    (fun g v => ownerRankedEmbedding kept owner g v) (Sigma.fst : OwnerRefinedVertex kept owner → V) (fun _ _ => rfl)
    (ownerRankedProjection_surjective kept owner) simple sub (fun {i j x y} => @unique i j x y) safe

/-- At half cutoff six, a sufficient exact projected mass from the
independently retained local rows yields the output-average caps. -/
theorem regularization_list_output_average_half_six_of_owner_ranked_section {n p s r : ℕ}
    (paths kept : Fin p → List (Fin n)) (owner : Fin p → Fin s) (ordered : Monotone owner)
    (supports : Fin s → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (localUnique : ∀ ⦃i j x y⦄, owner i=owner j → i≠j →
      x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (localSafe : ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : Fin p // owner i=g} => kept i.val))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (retained : (∑ i, (paths i).length)≤r*projectSectionMaximumMass
      (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i))) Sigma.fst) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨select,_,restricted,unique,safe,mass⟩ := exists_ownerRankedSection_repair_attaining_maximum
    paths kept owner ordered supports simple sub (fun {_ _} => on) girth (fun {i j x y} => @localUnique i j x y) localSafe
  exact regularization_list_output_average_half_six_of_triangle_interval_repair
    paths _ simple free restricted (fun {i j x y} => @unique i j x y) safe hn hp dense long (mass.symm ▸ retained)

/-- A sufficient floor on the exact projected mass also gives the four
original-average caps when it pays the width and lower peeling charges. -/
theorem regularization_list_frozen_half_six_of_owner_ranked_section {n p s L : ℕ}
    (paths kept : Fin p → List (Fin n)) (owner : Fin p → Fin s) (ordered : Monotone owner)
    (supports : Fin s → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (localUnique : ∀ ⦃i j x y⦄, owner i=owner j → i≠j →
      x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (localSafe : ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : Fin p // owner i=g} => kept i.val))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (floor : L≤projectSectionMaximumMass
      (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i))) Sigma.fst)
    (room : let M := ∑ i, (paths i).length
      (frozenLowerPeelCharge n p M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/n)*n:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/p)*p:ℕ):ℝ))) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨select,_,restricted,unique,safe,mass⟩ := exists_ownerRankedSection_repair_attaining_maximum
    paths kept owner ordered supports simple sub (fun {_ _} => on) girth (fun {i j x y} => @localUnique i j x y) localSafe
  exact regularization_list_frozen_half_six_of_section_floor paths _ simple free restricted
    (fun {i j x y} => @unique i j x y) safe hn hp dense long (mass.symm ▸ floor) le_rfl room

/-- Distinct nonempty input admits a distinct nonempty output-average
witness under the same exact mass condition. -/
theorem regularization_literal_output_average_half_six_of_owner_ranked_section {n p s r : ℕ}
    (paths kept : Fin p → List (Fin n)) (owner : Fin p → Fin s) (ordered : Monotone owner)
    (supports : Fin s → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (localUnique : ∀ ⦃i j x y⦄, owner i=owner j → i≠j →
      x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (localSafe : ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : Fin p // owner i=g} => kept i.val))
    (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length)
    (retained : (∑ i, (paths i).length)≤r*projectSectionMaximumMass
      (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i))) Sigma.fst) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨select,_,restricted,unique,safe,mass⟩ := exists_ownerRankedSection_repair_attaining_maximum
    paths kept owner ordered supports simple sub (fun {_ _} => on) girth (fun {i j x y} => @localUnique i j x y) localSafe
  exact regularization_literal_output_average_half_six_of_triangle_interval_repair
    paths _ distinct (fun i => ⟨nonempty i,simple i⟩) free restricted
    (fun {i j x y} => @unique i j x y) safe hn hp dense (mass.symm ▸ retained)

/-- The original-average witness can also be chosen distinct and nonempty
when the original rows satisfy those conditions. -/
theorem regularization_literal_frozen_half_six_of_owner_ranked_section {n p s L : ℕ}
    (paths kept : Fin p → List (Fin n)) (owner : Fin p → Fin s) (ordered : Monotone owner)
    (supports : Fin s → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (localUnique : ∀ ⦃i j x y⦄, owner i=owner j → i≠j →
      x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (localSafe : ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : Fin p // owner i=g} => kept i.val))
    (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length)
    (floor : L≤projectSectionMaximumMass
      (fun i => (kept i).map (ownerRankedEmbedding kept owner (owner i))) Sigma.fst)
    (room : let M := ∑ i, (paths i).length
      (frozenLowerPeelCharge n p M:ℝ) < (L:ℝ) -
        (L:ℝ)^2/(4*(((4*M/n)*n:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/p)*p:ℕ):ℝ))) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,oneToOne,nonemptyOut,simpleOut,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct nonempty simple free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_owner_ranked_section
        paths kept owner ordered supports simple sub (fun {_ _} => on) girth
        (fun {i j x y} => @localUnique i j x y) localSafe free hn hp dense long floor room)
  exact ⟨v,vFit,q,qFit,clean,oneToOne,fun i => ⟨nonemptyOut i,simpleOut i⟩,allowed,lower,upper,caps⟩

/-- For arbitrarily interleaved supports with independently repaired local rows,
the exact optimal colored section lies within the original row and
vertex budgets and satisfies the joint safety conditions. -/
theorem exists_ownerColoredSection_repair_attaining_maximum {I V : Type*} {n : ℕ}
    [LinearOrder I] [DecidableEq V] [Fintype I] [Fintype V]
    (paths kept : I → List V) (owner : I → Fin n) (supports : Fin n → List V)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (localUnique : ∀ ⦃i j x y⦄, owner i=owner j → i≠j →
      x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y)
    (localSafe : ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : I // owner i=g} => kept i.val)) :
    let refined (i : I) := (kept i).map (ownerColoredLabel kept owner (owner i))
    ∃ select : V → OwnerColoredVertex kept owner, Function.RightInverse select Sigma.fst ∧
      let clean := projectSectionRows refined Sigma.fst select
      (∀ i, (clean i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i≠j → x∈clean i → x∈clean j → y∈clean i → y∈clean j → x=y) ∧
      HalfSixIntervalTrianglesSafe clean ∧
      (∑ i, (clean i).length)=projectSectionMaximumMass refined Sigma.fst := by
  have keptSimple (i : I) : (kept i).Nodup := (sub i).nodup (simple i)
  obtain ⟨unique,safe⟩ := ownerColoredRows_repair kept owner supports keptSimple
    (fun {i _} h => on ((sub i).subset h)) girth (fun {i j x y} => @localUnique i j x y) localSafe
  exact exists_projected_relabeling_repair_attaining_maximum paths kept owner
    (ownerColoredLabel kept owner) Sigma.fst (fun _ _ => rfl)
    (ownerColoredProjection_surjective kept owner) simple sub (fun {i j x y} => @unique i j x y) safe

end OnlineReachabilityPreservers
