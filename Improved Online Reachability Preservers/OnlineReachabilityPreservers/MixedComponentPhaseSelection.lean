import OnlineReachabilityPreservers.DegreeTwoComponentPhaseTransport
import OnlineReachabilityPreservers.HalfFiveAcyclicRowOppositeCleaning

/-! Combine fixed forest masks with rotating cycle masks. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A fixed degree-one mask retaining at least two thirds of a component. -/
structure FixedComponentMask (c : G.ConnectedComponent) where
  kept : Finset V
  inside : ∀ x ∈ kept, G.connectedComponentMk x = c
  safe : HasAtMostOneNeighbor G.Adj kept
  dense : 2*phaseComponentSize c ≤ 3*kept.card

/-- A fixed degree-one mask whose surplus covers every occupied edge. -/
structure BudgetedFixedComponentMask (c : G.ConnectedComponent) where
  kept : Finset V
  inside : ∀ x ∈ kept, G.connectedComponentMk x = c
  safe : HasAtMostOneNeighbor G.Adj kept
  balance : 6*phaseComponentSize c + (occupiedMaskEndpoints G kept).card ≤ 10*kept.card

/-- A two-thirds mask always has enough surplus. -/
def FixedComponentMask.toBudgeted {c : G.ConnectedComponent} (mask : FixedComponentMask c) :
    BudgetedFixedComponentMask c where
  kept := mask.kept
  inside := mask.inside
  safe := mask.safe
  balance := by
    have occupied : (occupiedMaskEndpoints G mask.kept).card ≤ mask.kept.card :=
      card_le_card (filter_subset _ _)
    have dense := mask.dense
    omega

/-- An acyclic component supplies a two-thirds fixed mask. -/
theorem fixedMask_of_acyclic_component [LinearOrder V] (c : G.ConnectedComponent)
    (forest : (G.induce c.supp).IsAcyclic) : Nonempty (FixedComponentMask c) := by
  classical
  let S := ↥c.supp
  let emb : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨kept,_,safe,large⟩ := exists_large_induced_degree_one_of_acyclic forest (univ : Finset S)
  have exactSize : phaseComponentSize c = Fintype.card S := by
    rw [phaseComponentSize, Fintype.card_of_subtype]
    intro x
    simp
  refine ⟨⟨kept.map emb,?_,?_,?_⟩⟩
  · intro x member
    obtain ⟨a,_,rfl⟩ := mem_map.mp member
    exact a.property
  · intro x y z hx hy hz xy xz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hz
    have lift {x y : S} (edge : G.Adj (emb x) (emb y)) : (G.induce c.supp).Adj x y :=
      induce_adj.mpr edge
    exact congrArg emb (safe ha hb hd (xy.imp lift lift) (xz.imp lift lift))
  · simpa only [exactSize,card_univ,card_map] using large

private theorem fixedMask_of_size_two (c : G.ConnectedComponent) (two : phaseComponentSize c = 2) :
    Nonempty (FixedComponentMask c) := by
  let kept := (univ : Finset V).filter fun v => v ∈ c.supp
  refine ⟨⟨kept,fun x on => (mem_filter.mp on).2,?_,?_⟩⟩
  · intro x y z onX onY onZ xy xz
    by_contra distinct
    have notY := (xy.elim id SimpleGraph.Adj.symm).ne
    have notZ := (xz.elim id SimpleGraph.Adj.symm).ne
    have incl : ({x,y,z} : Finset V) ⊆ kept := by
      intro w on
      simp only [mem_insert,mem_singleton] at on
      rcases on with rfl | rfl | rfl <;> assumption
    have too := card_le_card incl
    have size : kept.card = 2 := two
    simp [notY,notZ,distinct,size] at too
  · change 2*phaseComponentSize c ≤ 3*phaseComponentSize c
    omega

/-- Safe phase masks that keep three fifths on average, and keep each
edge in at most three sevenths of the phases. -/
structure PassiveComponentMasks (c : G.ConnectedComponent) where
  count : ℕ
  positive : 0 < count
  mask : Fin count → Finset V
  inside : ∀ a x, x ∈ mask a → G.connectedComponentMk x = c
  safe : ∀ a, HasAtMostOneNeighbor G.Adj (mask a)
  mass : (3*count)*phaseComponentSize c ≤ 5*(∑ a, (mask a).card)
  edgeBound : ∀ (d : G.Dart), G.connectedComponentMk d.fst = c →
    7*((univ : Finset (Fin count)).filter
      (fun a => d.fst ∈ mask a ∧ d.snd ∈ mask a)).card ≤ 3*count

private structure MixedComponentPhases (c : G.ConnectedComponent)
    (fixed hit : Prop) (fixedMask : Finset V) (targetSize : ℕ := phaseComponentSize c) where
  count : ℕ
  positive : 0 < count
  mask : Fin count → Finset V
  inside : ∀ a x, x ∈ mask a → G.connectedComponentMk x = c
  soft : Prop
  charged : Prop
  port : soft → Fin count → G.Dart
  softSize : soft → targetSize = 7
  five : soft → ∀ a, (mask a).card = 5
  pivotInside : ∀ h a, (port h a).fst ∈ mask a
  softUnfixed : soft → ¬fixed
  softClear : soft → ¬hit
  chargeHit : charged → hit
  fixedCount : fixed → count = 1
  fixedAgrees : fixed → ∀ a, mask a = fixedMask
  passive : ¬fixed → ¬soft →
    (3*count)*targetSize ≤
      5*(∑ a, (mask a).card)+count*(if charged then 1 else 0)
  edgeBound : ¬fixed → ∀ (d : G.Dart), G.connectedComponentMk d.fst = c → targetSize ≠ 2 →
    7*((univ : Finset (Fin count)).filter (fun a => d.fst ∈ mask a ∧ d.snd ∈ mask a)).card ≤ 3*count
  conflict : ∀ a (d e : G.Dart), d.fst = e.fst → d.snd ≠ e.snd →
    d.fst ∈ mask a → d.snd ∈ mask a → e.snd ∈ mask a →
    ∃ h : soft, port h a = d ∨ port h a = e

private noncomputable def mixedFixedPhases {c : G.ConnectedComponent} {fixed hit : Prop}
    (h : fixed) (data : BudgetedFixedComponentMask c) :
    MixedComponentPhases c fixed hit data.kept where
  count := 1
  positive := by decide
  mask := fun _ => data.kept
  inside := fun _ => data.inside
  soft := False
  charged := False
  port := False.elim
  softSize := False.elim
  five := False.elim
  pivotInside := fun h => h.elim
  softUnfixed := False.elim
  softClear := False.elim
  chargeHit := False.elim
  fixedCount := fun _ => rfl
  fixedAgrees := fun _ _ => rfl
  passive := fun notFixed => (notFixed h).elim
  edgeBound := fun notFixed => (notFixed h).elim
  conflict := by
    intro a d e center different onX onY onZ
    exact (different (data.safe onX onY onZ (Or.inl d.adj) (Or.inl (center.symm ▸ e.adj)))).elim

private noncomputable def mixedPassivePhases {c : G.ConnectedComponent}
    {fixed hit : Prop} {fixedMask : Finset V} (notFixed : ¬fixed)
    (data : PassiveComponentMasks c) :
    MixedComponentPhases c fixed hit fixedMask where
  count := data.count
  positive := data.positive
  mask := data.mask
  inside := data.inside
  soft := False
  charged := False
  port := False.elim
  softSize := False.elim
  five := False.elim
  pivotInside := fun h => h.elim
  softUnfixed := False.elim
  softClear := False.elim
  chargeHit := False.elim
  fixedCount := fun h => (notFixed h).elim
  fixedAgrees := fun h => (notFixed h).elim
  passive := fun _ _ => by simpa using data.mass
  edgeBound := fun _ d loc _ => data.edgeBound d loc
  conflict := by
    intro a d e center different onX onY onZ
    exact (different (data.safe a onX onY onZ (Or.inl d.adj) (Or.inl (center.symm ▸ e.adj)))).elim

private noncomputable def mixedRotatingPhases {c : G.ConnectedComponent} {fixed hit : Prop} {fixedMask : Finset V}
    (notFixed : ¬fixed) (data : ComponentMaskPlan c)
    (softClear : data.soft → ¬hit) (chargeHit : data.charged → hit) :
    MixedComponentPhases c fixed hit fixedMask where
  count := data.count
  positive := data.positive
  mask := data.mask
  inside := data.inside
  soft := data.soft
  charged := data.charged
  port := data.port
  softSize := data.softSize
  five := data.five
  pivotInside := data.pivotInside
  softUnfixed := fun _ => notFixed
  softClear := softClear
  chargeHit := chargeHit
  fixedCount := fun yes => (notFixed yes).elim
  fixedAgrees := fun yes => (notFixed yes).elim
  passive := fun _ notSoft => (Nat.le_add_right _ _).trans (data.passive notSoft)
  edgeBound := fun _ => data.edgeBound
  conflict := data.conflict

private noncomputable def mixedPhases_of_degreeTwo {c : G.ConnectedComponent}
    {fixed hit : Prop} {fixedMask : Finset V}
    (notFixed : ¬fixed) (model : DegreeTwoComponentModel G c)
    (noSquare : ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    MixedComponentPhases c fixed hit fixedMask := by
  classical
  cases model with
  | line n positive loc edges =>
    exact mixedRotatingPhases notFixed
      (transportComponentMaskPlan (.line n positive loc edges) (pathCoordinatePhasePlan positive) False.elim)
      False.elim False.elim
  | ring n loc edges closed =>
    have noFour : n+3 ≠ 4 := by
      let embed : cycleGraph (n+3) →g G :=
        ⟨fun x => (loc x).val,fun {a b} edge => (edges a b).mpr edge⟩
      have inj : Function.Injective embed := fun _ _ eq =>
        loc.injective (Subtype.ext eq)
      let witness := (cycleGraph.cycle n).map embed
      have cycle := cycleGraph.isCycle_cycle (n := n) |>.map inj
      have start : embed 0 ∈ c.supp := (loc 0).property
      have longer := noSquare witness cycle start
      simpa only [witness,Walk.length_map,cycleGraph.length_cycle] using longer
    by_cases seven : n = 4
    · subst n
      let chart : DegreeTwoComponentModel G c := .ring 4 loc edges closed
      by_cases yes : hit
      · exact mixedRotatingPhases notFixed
          (transportComponentMaskPlan chart (cycleCoordinatePhasePlan noFour) False.elim)
          False.elim (fun _ => yes)
      · exact mixedRotatingPhases notFixed
          (transportComponentMaskPlan chart softSevenCoordinatePhasePlan (fun _ => rfl))
          (fun _ => yes) False.elim
    · let chart : DegreeTwoComponentModel G c := .ring n loc edges closed
      exact mixedRotatingPhases notFixed
        (transportComponentMaskPlan chart (cycleCoordinatePhasePlan noFour) False.elim)
        False.elim (fun h => by
          change n+3=7 at h
          exact (seven (by omega)).elim)

omit [Fintype V] in
private theorem zero_edge_retention {k : ℕ} (mask : Fin k → Finset V)
    (x y : V) (noActive : ∀ b, ¬(x ∈ mask b ∧ y ∈ mask b)) :
    7*((univ : Finset (Fin k)).filter (fun b => x ∈ mask b ∧ y ∈ mask b)).card ≤ 3*k := by
  have empty : (univ : Finset (Fin k)).filter (fun b => x ∈ mask b ∧ y ∈ mask b) = ∅ :=
    filter_eq_empty_iff.mpr (fun b _ => noActive b)
  rw [empty,card_empty,mul_zero]
  exact Nat.zero_le _

/-- A component excluded from the target supplies one empty phase. -/
private noncomputable def omittedComponentPhases {c : G.ConnectedComponent}
    {fixed hit : Prop} {fixedMask : Finset V} (notFixed : ¬ fixed) :
    MixedComponentPhases c fixed hit fixedMask 0 where
  count := 1
  positive := by decide
  mask := fun _ => ∅
  inside := fun _ _ on => (notMem_empty _ on).elim
  soft := False
  charged := False
  port := False.elim
  softSize := False.elim
  five := False.elim
  pivotInside := fun h => h.elim
  softUnfixed := False.elim
  softClear := False.elim
  chargeHit := False.elim
  fixedCount := fun h => (notFixed h).elim
  fixedAgrees := fun h => (notFixed h).elim
  passive := fun _ _ => by simp
  edgeBound := fun _ d _ _ => zero_edge_retention (fun _ => ∅) d.fst d.snd (by simp)
  conflict := fun _ d _ _ _ on => (notMem_empty d.fst on).elim

/-- Count only the components that are supplied with repair masks. -/
noncomputable def coveredPhaseComponentSize (omitted : Finset G.ConnectedComponent)
    (c : G.ConnectedComponent) : ℕ :=
  if c ∈ omitted then 0 else phaseComponentSize c

/-- Assemble the known component masks while dropping the omitted components
before the reciprocal choices are made. -/
noncomputable def mixedReciprocalComponentPhases_of_local_masks_with_omissions (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (omitted : Finset G.ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    TargetedReciprocalComponentPhases G mate (coveredPhaseComponentSize omitted) := by
  classical
  let C := G.ConnectedComponent
  let fixed (c : C) := c ∉ omitted ∧ Nonempty (BudgetedFixedComponentMask c)
  let fixedMask (c : C) : Finset V := if h : fixed c then (Classical.choice h.2).kept else ∅
  let comp (d : G.Dart) := G.connectedComponentMk d.fst
  let supports (d : G.Dart) := fixed (comp (mate d)) ∧
    (mate d).fst ∈ fixedMask (comp (mate d)) ∧ (mate d).snd ∈ fixedMask (comp (mate d))
  let hit (c : C) := ∃ d : G.Dart, comp d = c ∧ supports d
  let plan (c : C) : MixedComponentPhases c (fixed c) (hit c) (fixedMask c)
      (coveredPhaseComponentSize omitted c) := by
    by_cases drop : c ∈ omitted
    · have notFixed : ¬ fixed c := fun yes => yes.1 drop
      simpa only [coveredPhaseComponentSize, ite_eq_left drop] using
        (omittedComponentPhases (fixedMask := fixedMask c) (hit := hit c) notFixed)
    have keptPlan : MixedComponentPhases c (fixed c) (hit c) (fixedMask c) := by
      by_cases yes : fixed c
      · rw [show fixedMask c = (Classical.choice yes.2).kept from dite_eq_left yes]
        exact mixedFixedPhases yes (Classical.choice yes.2)
      · have noFixed : ¬Nonempty (BudgetedFixedComponentMask c) := fun found => yes ⟨drop, found⟩
        by_cases passive : Nonempty (PassiveComponentMasks c)
        · exact mixedPassivePhases yes (Classical.choice passive)
        · have degree := ((shape c drop).resolve_left noFixed).resolve_left passive
          exact mixedPhases_of_degreeTwo yes
            (Classical.choice (degreeTwo_component_model_of_local_degree c degree)) (noSquare c degree)
    simpa only [coveredPhaseComponentSize, ite_eq_right drop] using keptPlan
  let soft : Finset C := univ.filter fun c => (plan c).soft
  let charged : Finset C := univ.filter fun c => (plan c).charged
  have soft_iff (c : C) : c ∈ soft ↔ (plan c).soft := by simp [soft]
  have charged_iff (c : C) : c ∈ charged ↔ (plan c).charged := by simp [charged]
  let witness (a : ↥charged) :=
    Classical.choose ((plan a.val).chargeHit ((charged_iff a.val).mp a.property))
  have witnessSpec (a : ↥charged) : comp (witness a) = a.val ∧ supports (witness a) :=
    Classical.choose_spec ((plan a.val).chargeHit ((charged_iff a.val).mp a.property))
  let credit (c : C) := (charged.attach.filter fun a => comp (mate (witness a)) = c).card
  have fixedCredit {c : C} (notFixed : ¬fixed c) : credit c = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a whereHit
    exact notFixed ((mem_filter.mp whereHit).2 ▸ (witnessSpec a).2.1)
  have cover : charged.card = ∑ c : C, credit c := by
    rw [← card_attach]
    exact card_eq_sum_card_fiberwise (f := fun a => comp (mate (witness a))) (t := univ) (fun _ _ => mem_univ _)
  have fixedBound (c : C) (yes : fixed c) :
      3*coveredPhaseComponentSize omitted c+credit c ≤ 5*(fixedMask c).card := by
    rw [coveredPhaseComponentSize, ite_eq_right yes.1]
    let localMask := Classical.choice yes.2
    have eq : fixedMask c = localMask.kept := dite_eq_left yes
    have safe : HasAtMostOneNeighbor G.Adj (fixedMask c) := eq.symm ▸ localMask.safe
    have balance : 6*phaseComponentSize c + (occupiedMaskEndpoints G (fixedMask c)).card ≤
        10*(fixedMask c).card := eq.symm ▸ localMask.balance
    have capacity : 2*credit c ≤ (occupiedMaskEndpoints G (fixedMask c)).card :=
      two_mul_reciprocal_charges_le_occupied_endpoints mate involution reverses charged witness
        (fun a => (witnessSpec a).1) c (fixedMask c) safe
        (fun a eq => eq ▸ (witnessSpec a).2.2)
    exact fixed_component_credit_of_occupied_endpoints _ _ _ _ balance capacity
  refine { choices := fun c => (plan c).count
           positive := fun c => (plan c).positive
           mask := fun c => (plan c).mask
           inside := fun c => (plan c).inside
           soft := soft
           charged := charged
           port := fun c on => (plan c).port ((soft_iff c).mp on)
           softSize := fun c on => (plan c).softSize ((soft_iff c).mp on)
           five := fun c on => (plan c).five ((soft_iff c).mp on)
           pivotInside := fun c on => (plan c).pivotInside ((soft_iff c).mp on)
           credit := credit
           softCredit := fun c on => fixedCredit ((plan c).softUnfixed ((soft_iff c).mp on))
           covered := cover.le
           passiveBudget := ?_
           softPortProbability := ?_
           conflict := ?_ }
  · intro c notSoft
    by_cases yes : fixed c
    · have count := (plan c).fixedCount yes
      simp only [(plan c).fixedAgrees yes,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,count,one_mul,mul_one,Nat.cast_id]
      exact (fixedBound c yes).trans (Nat.le_add_right _ _)
    · rw [fixedCredit yes,mul_zero,add_zero]
      simpa only [charged_iff] using (plan c).passive yes (fun h => notSoft ((soft_iff c).mpr h))
  · intro c on a
    let d := (plan c).port ((soft_iff c).mp on) a
    let q := comp (mate d)
    dsimp only
    by_cases yes : fixed q
    · have noHit : ¬hit c := (plan c).softClear ((soft_iff c).mp on)
      have noActive (b : Fin (plan q).count) :
          ¬((mate d).fst ∈ (plan q).mask b ∧ (mate d).snd ∈ (plan q).mask b) := by
        intro both
        rw [(plan q).fixedAgrees yes b] at both
        exact noHit ⟨d,(plan c).inside a _ ((plan c).pivotInside ((soft_iff c).mp on) a),yes,both⟩
      exact zero_edge_retention (plan q).mask (mate d).fst (mate d).snd noActive
    · apply (plan q).edgeBound yes (mate d) rfl
      by_cases skip : q ∈ omitted
      · simp [coveredPhaseComponentSize, skip]
      · rw [coveredPhaseComponentSize, ite_eq_right skip]
        exact fun h => yes ⟨skip, (fixedMask_of_size_two q h).map FixedComponentMask.toBudgeted⟩
  · intro c a d e center different onD onDS onES
    obtain ⟨isSoft, choose⟩ := (plan c).conflict a d e center different onD onDS onES
    exact ⟨(soft_iff c).mpr isSoft,choose⟩

/-- Assemble fixed, passive, and degree-two rotating component masks. -/
noncomputable def mixedReciprocalComponentPhases_of_local_masks (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (shape : ∀ c : G.ConnectedComponent, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    BudgetedReciprocalComponentPhases G mate := by
  have target : coveredPhaseComponentSize (G := G) ∅ = phaseComponentSize := by
    funext c
    simp [coveredPhaseComponentSize]
  let data : TargetedReciprocalComponentPhases G mate phaseComponentSize :=
    target ▸ mixedReciprocalComponentPhases_of_local_masks_with_omissions mate involution reverses ∅
      (fun c _ => shape c) noSquare
  exact { data with }

/-- The component sizes in the omitted and retained parts account for all vertices. -/
theorem coveredPhaseComponentSize_accounting (omitted : Finset G.ConnectedComponent) :
    (∑ c, coveredPhaseComponentSize omitted c) + (∑ c ∈ omitted, phaseComponentSize c) =
      Fintype.card V := by
  have removed : (∑ c ∈ omitted, phaseComponentSize c) =
      ∑ c : G.ConnectedComponent, if c ∈ omitted then phaseComponentSize c else 0 := by
    rw [← sum_filter]
    apply sum_congr
    · ext c
      simp
    · exact fun _ _ => rfl
  rw [removed, ← sum_add_distrib]
  calc
    _ = ∑ c : G.ConnectedComponent, phaseComponentSize c := by
      apply sum_congr rfl
      intro c _
      by_cases on : c ∈ omitted <;> simp [coveredPhaseComponentSize, on]
    _ = Fintype.card V := by
      simpa only [card_univ, phaseComponentSize, ConnectedComponent.mem_supp_iff] using
        (card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset G.ConnectedComponent))
          (f := G.connectedComponentMk) (fun _ _ => mem_univ _)).symm

/-- Three-fifths retention for the vertices of the covered components. -/
theorem exists_large_reciprocal_degree_one_selection_of_local_masks_with_omissions
    (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (omitted : Finset G.ConnectedComponent)
    (shape : ∀ c ∉ omitted, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    ∃ kept : Finset V, 3*Fintype.card V ≤
        5*kept.card + 3*(∑ c ∈ omitted, phaseComponentSize c) ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd := by
  obtain ⟨kept, enough, safe⟩ :=
    exists_large_reciprocal_degree_one_selection_of_credits_for_target mate
      (coveredPhaseComponentSize omitted) separate
      (mixedReciprocalComponentPhases_of_local_masks_with_omissions mate involution reverses
        omitted shape noSquare)
  have account := coveredPhaseComponentSize_accounting omitted
  exact ⟨kept, by omega, safe⟩

/-- The construction when fixed and degree-two masks suffice. -/
noncomputable def mixedReciprocalComponentPhases_of_budgeted_masks (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (shape : ∀ c : G.ConnectedComponent, Nonempty (BudgetedFixedComponentMask c) ∨
      ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    BudgetedReciprocalComponentPhases G mate :=
  mixedReciprocalComponentPhases_of_local_masks mate involution reverses
    (fun c => (shape c).imp id Or.inr) noSquare

/-- The same construction for fixed masks certified by their two-thirds
retention bound. -/
noncomputable def mixedReciprocalComponentPhases_of_fixed_masks (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (shape : ∀ c : G.ConnectedComponent, Nonempty (FixedComponentMask c) ∨
      ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    BudgetedReciprocalComponentPhases G mate :=
  mixedReciprocalComponentPhases_of_budgeted_masks mate involution reverses
    (fun c => (shape c).imp (fun h => h.map FixedComponentMask.toBudgeted) id) noSquare

/-- The construction with forests providing the fixed masks. -/
noncomputable def mixedReciprocalComponentPhases [LinearOrder V] (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (shape : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsAcyclic ∨
      ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4) :
    BudgetedReciprocalComponentPhases G mate :=
  mixedReciprocalComponentPhases_of_fixed_masks mate involution reverses
    (fun c => (shape c).imp (fixedMask_of_acyclic_component c) id)
    (fun _ _ {_} walk cycle _ => noSquare walk cycle)

/-- Components may supply either their own fixed or safe phase masks.
Otherwise use the rotating construction on a degree-two component. -/
theorem exists_large_reciprocal_degree_one_selection_of_local_masks
    (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (shape : ∀ c : G.ConnectedComponent, Nonempty (BudgetedFixedComponentMask c) ∨
      Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    ∃ kept : Finset V, 3*Fintype.card V ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  exists_large_reciprocal_degree_one_selection_of_credits mate separate
    (mixedReciprocalComponentPhases_of_local_masks mate involution reverses shape noSquare)

/-- A fixed mask can be used whenever its surplus covers its occupied
edges. Other components use the degree-two phase construction. -/
theorem exists_large_reciprocal_degree_one_selection_of_budgeted_masks
    (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (shape : ∀ c : G.ConnectedComponent, Nonempty (BudgetedFixedComponentMask c) ∨
      ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    ∃ kept : Finset V, 3*Fintype.card V ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  exists_large_reciprocal_degree_one_selection_of_credits mate separate
    (mixedReciprocalComponentPhases_of_budgeted_masks mate involution reverses shape noSquare)

/-- With suitable fixed masks, only the unhandled components need
degree two and local square exclusion. -/
theorem exists_large_reciprocal_degree_one_selection_of_fixed_masks
    (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (shape : ∀ c : G.ConnectedComponent, Nonempty (FixedComponentMask c) ∨
      ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ c : G.ConnectedComponent, (∀ v ∈ c.supp, G.degree v ≤ 2) →
      ∀ {v} (walk : G.Walk v v), walk.IsCycle → v ∈ c.supp → walk.length ≠ 4) :
    ∃ kept : Finset V, 3*Fintype.card V ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  exists_large_reciprocal_degree_one_selection_of_credits mate separate
    (mixedReciprocalComponentPhases_of_fixed_masks mate involution reverses shape noSquare)

/-- A square-free graph whose components are forests or have maximum degree
two admits a reciprocal degree-one selection keeping three fifths. -/
theorem mixed_exists_large_reciprocal_degree_one_selection [LinearOrder V]
    (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (shape : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsAcyclic ∨
      ∀ v ∈ c.supp, G.degree v ≤ 2)
    (noSquare : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4) :
    ∃ kept : Finset V, 3*Fintype.card V ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  exists_large_reciprocal_degree_one_selection_of_credits mate separate
    (mixedReciprocalComponentPhases mate involution reverses shape noSquare)

/-- Safe sparse-edge phases on a coordinate graph transport to an
adjacency-preserving copy of that graph on the component vertices. -/
theorem passiveComponentMasks_of_component_coordinates {W : Type*} [Fintype W]
    {H : SimpleGraph W} {c : G.ConnectedComponent}
    (position : W ≃ ↥c.supp)
    (adjacency : ∀ a b, G.Adj (position a).val (position b).val ↔ H.Adj a b)
    (count : ℕ) (positive : 0 < count) (mask : Fin count → Finset W)
    (safe : ∀ a, HasAtMostOneNeighbor H.Adj (mask a))
    (mass : (3*count)*Fintype.card W ≤ 5*(∑ a, (mask a).card))
    (edgeBound : ∀ {x y}, H.Adj x y →
      7*((univ : Finset (Fin count)).filter (fun a => x ∈ mask a ∧ y ∈ mask a)).card ≤ 3*count) :
    Nonempty (PassiveComponentMasks c) := by
  let emb : W ↪ V := position.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let kept (a : Fin count) := (mask a).map emb
  have exactSize : phaseComponentSize c = Fintype.card W := by
    rw [Fintype.card_congr position,phaseComponentSize,Fintype.card_of_subtype]
    intro x
    simp
  have lift {x y : W} (adj : G.Adj (emb x) (emb y)) : H.Adj x y := (adjacency _ _).mp adj
  refine ⟨⟨count,positive,kept,?_,?_,?_,?_⟩⟩
  · intro a x on
    obtain ⟨b,_,rfl⟩ := mem_map.mp on
    exact (position b).property
  · intro a x y z onX onY onZ xy xz
    obtain ⟨u,uOn,rfl⟩ := mem_map.mp onX
    obtain ⟨v,vOn,rfl⟩ := mem_map.mp onY
    obtain ⟨w,wOn,rfl⟩ := mem_map.mp onZ
    exact congrArg emb (safe a uOn vOn wOn (xy.imp lift lift) (xz.imp lift lift))
  · simpa only [exactSize,kept,card_map] using mass
  · intro d on
    have endOn : G.connectedComponentMk d.snd = c :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj d.adj.symm).trans on
    let x : ↥c.supp := ⟨d.fst,on⟩
    let y : ↥c.supp := ⟨d.snd,endOn⟩
    let u := position.symm x
    let v := position.symm y
    have left : emb u = d.fst := congrArg Subtype.val (position.apply_symm_apply x)
    have right : emb v = d.snd := congrArg Subtype.val (position.apply_symm_apply y)
    have uv : H.Adj u v := lift (by rw [left,right]; exact d.adj)
    have filters :
        ((univ : Finset (Fin count)).filter (fun a => d.fst ∈ kept a ∧ d.snd ∈ kept a)) =
          univ.filter (fun a => u ∈ mask a ∧ v ∈ mask a) := by
      ext a
      have mem (b : W) : emb b ∈ kept a ↔ b ∈ mask a := by simp [kept]
      simp only [mem_filter,← left,← right,mem]
    rw [filters]
    exact edgeBound uv

end OnlineReachabilityPreservers
