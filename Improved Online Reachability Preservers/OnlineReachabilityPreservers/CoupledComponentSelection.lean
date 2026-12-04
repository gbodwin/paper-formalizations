import OnlineReachabilityPreservers.CoupledComponentPhaseBudgets

/-! Assemble component phase selections on a graph with reciprocal edges. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The number of vertices in a connected component. -/
noncomputable def phaseComponentSize (c : G.ConnectedComponent) : ℕ :=
  ((univ : Finset V).filter fun v => v ∈ c.supp).card

/-- A choice of masks and repair ports for each component. Soft components
are allowed a single repair port at each phase. Charged components use
degree-one masks and fund their small deficit through reciprocal edges
into two-vertex components. -/
structure ReciprocalComponentPhases (G : SimpleGraph V) (mate : G.Dart → G.Dart) where
  choices : G.ConnectedComponent → ℕ
  positive : ∀ c, 0 < choices c
  mask : ∀ c, Fin (choices c) → Finset V
  inside : ∀ c a x, x ∈ mask c a → G.connectedComponentMk x = c
  soft : Finset G.ConnectedComponent
  charged : Finset G.ConnectedComponent
  port : ∀ c ∈ soft, Fin (choices c) → G.Dart
  softSize : ∀ c ∈ soft, phaseComponentSize c = 7
  five : ∀ c ∈ soft, ∀ a, (mask c a).card = 5
  pivotInside : ∀ c h a, (port c h a).fst ∈ mask c a
  softSeparate : ∀ c h a, phaseComponentSize (G.connectedComponentMk (mate (port c h a)).fst) ≠ 2
  passiveBudget : ∀ c ∉ soft,
    (3*(choices c))*phaseComponentSize c +
      (4*(choices c))*(if phaseComponentSize c = 2 then 1 else 0) ≤
      5*(∑ a, (mask c a).card) + (choices c)*(if c ∈ charged then 1 else 0)
  edgeProbability : ∀ d : G.Dart, let c := G.connectedComponentMk d.fst
    phaseComponentSize c ≠ 2 →
    7*((univ : Finset (Fin (choices c))).filter
      (fun a => d.fst ∈ mask c a ∧ d.snd ∈ mask c a)).card ≤ 3*(choices c)
  conflict : ∀ c a (d e : G.Dart), d.fst = e.fst → d.snd ≠ e.snd →
    d.fst ∈ mask c a → d.snd ∈ mask c a → e.snd ∈ mask c a →
    ∃ h : c ∈ soft, port c h a = d ∨ port c h a = e
  chargeDart : ∀ c ∈ charged, G.Dart
  chargeSource : ∀ c h, G.connectedComponentMk (chargeDart c h).fst = c
  chargeTarget : ∀ c h, phaseComponentSize (G.connectedComponentMk (mate (chargeDart c h)).fst) = 2

/-- Component masks with a variable surplus budget. The probability cap
is needed only for the reciprocal edge of each designated soft port. -/
structure BudgetedReciprocalComponentPhases (G : SimpleGraph V) (mate : G.Dart → G.Dart) where
  choices : G.ConnectedComponent → ℕ
  positive : ∀ c, 0 < choices c
  mask : ∀ c, Fin (choices c) → Finset V
  inside : ∀ c a x, x ∈ mask c a → G.connectedComponentMk x = c
  soft : Finset G.ConnectedComponent
  charged : Finset G.ConnectedComponent
  port : ∀ c ∈ soft, Fin (choices c) → G.Dart
  softSize : ∀ c ∈ soft, phaseComponentSize c = 7
  five : ∀ c ∈ soft, ∀ a, (mask c a).card = 5
  pivotInside : ∀ c h a, (port c h a).fst ∈ mask c a
  credit : G.ConnectedComponent → ℕ
  softCredit : ∀ c ∈ soft, credit c = 0
  covered : charged.card ≤ ∑ c, credit c
  passiveBudget : ∀ c ∉ soft,
    (3*(choices c))*phaseComponentSize c +
      (choices c)*credit c ≤
      5*(∑ a, (mask c a).card) + (choices c)*(if c ∈ charged then 1 else 0)
  softPortProbability : ∀ c h a, let d := mate (port c h a)
    let q := G.connectedComponentMk d.fst
    7*((univ : Finset (Fin (choices q))).filter
      (fun b => d.fst ∈ mask q b ∧ d.snd ∈ mask q b)).card ≤ 3*(choices q)
  conflict : ∀ c a (d e : G.Dart), d.fst = e.fst → d.snd ≠ e.snd →
    d.fst ∈ mask c a → d.snd ∈ mask c a → e.snd ∈ mask c a →
    ∃ h : c ∈ soft, port c h a = d ∨ port c h a = e

/-- Component phase data whose retention budget is measured on a
specified target size for each component. -/
structure TargetedReciprocalComponentPhases (G : SimpleGraph V) (mate : G.Dart → G.Dart)
    (targetSize : G.ConnectedComponent → ℕ) where
  choices : G.ConnectedComponent → ℕ
  positive : ∀ c, 0 < choices c
  mask : ∀ c, Fin (choices c) → Finset V
  inside : ∀ c a x, x ∈ mask c a → G.connectedComponentMk x = c
  soft : Finset G.ConnectedComponent
  charged : Finset G.ConnectedComponent
  port : ∀ c ∈ soft, Fin (choices c) → G.Dart
  softSize : ∀ c ∈ soft, targetSize c = 7
  five : ∀ c ∈ soft, ∀ a, (mask c a).card = 5
  pivotInside : ∀ c h a, (port c h a).fst ∈ mask c a
  credit : G.ConnectedComponent → ℕ
  softCredit : ∀ c ∈ soft, credit c = 0
  covered : charged.card ≤ ∑ c, credit c
  passiveBudget : ∀ c ∉ soft,
    (3*(choices c))*targetSize c +
      (choices c)*credit c ≤
      5*(∑ a, (mask c a).card) + (choices c)*(if c ∈ charged then 1 else 0)
  softPortProbability : ∀ c h a, let d := mate (port c h a)
    let q := G.connectedComponentMk d.fst
    7*((univ : Finset (Fin (choices q))).filter
      (fun b => d.fst ∈ mask q b ∧ d.snd ∈ mask q b)).card ≤ 3*(choices q)
  conflict : ∀ c a (d e : G.Dart), d.fst = e.fst → d.snd ≠ e.snd →
    d.fst ∈ mask c a → d.snd ∈ mask c a → e.snd ∈ mask c a →
    ∃ h : c ∈ soft, port c h a = d ∨ port c h a = e

/-- Assemble the local masks and remove marked pivots when their
reciprocal edges survive the initial choices. Every remaining vertex
has at most one retained edge with a retained reciprocal edge. -/
theorem exists_large_reciprocal_degree_one_selection_of_credits_for_target (mate : G.Dart → G.Dart)
    (targetSize : G.ConnectedComponent → ℕ)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (data : TargetedReciprocalComponentPhases G mate targetSize) :
    ∃ kept : Finset V, 3*(∑ c, targetSize c) ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd := by
  classical
  let C := G.ConnectedComponent
  let A (c : C) := Fin (data.choices c)
  let Ω := ∀ c, A c
  let nonempty (c : C) : Nonempty (A c) := ⟨⟨0, data.positive c⟩⟩
  let N := Fintype.card Ω
  let deficit (c : C) := if c ∈ data.charged then 1 else 0
  let component (d : G.Dart) : C := G.connectedComponentMk d.fst
  let other (c : C) (h : c ∈ data.soft) (a : A c) := component (mate (data.port c h a))
  let good (c : C) (h : c ∈ data.soft) (a : A c) : Finset (A (other c h a)) :=
    univ.filter fun b => (mate (data.port c h a)).fst ∈ data.mask (other c h a) b ∧
      (mate (data.port c h a)).snd ∈ data.mask (other c h a) b
  let keptAt (c : C) (f : Ω) : Finset V :=
    if h : c ∈ data.soft then
      letI : DecidableEq (A (other c h (f c))) := fun a b => Classical.propDecidable (a = b)
      if f (other c h (f c)) ∈ good c h (f c) then
        (data.mask c (f c)).erase (data.port c h (f c)).fst
      else data.mask c (f c)
    else data.mask c (f c)
  have enlarged (c : C) (f : Ω) : keptAt c f ⊆ data.mask c (f c) := by
    dsimp only [keptAt]
    split
    · split
      · exact erase_subset _ _
      · exact Subset.rfl
    · exact Subset.rfl
  have covered : (∑ c, deficit c) ≤ ∑ c, data.credit c := by
    simpa [deficit] using data.covered
  have budgets (c : C) :
      (3*N)*targetSize c + N*data.credit c ≤
        5*(∑ f, (keptAt c f).card) + N*deficit c := by
    by_cases soft : c ∈ data.soft
    · have seven := data.softSize c soft
      have apart (a : A c) : other c soft a ≠ c := by
        have pivot := data.inside c a _ (data.pivotInside c soft a)
        intro same
        exact separate _ (same.trans pivot.symm)
      have few (a : A c) : 7*(good c soft a).card ≤ 3*Fintype.card (A (other c soft a)) := by
        rw [Fintype.card_fin]
        exact data.softPortProbability c soft a
      have localBudget := soft_seven_cycle_repair_budget c (other c soft) apart (good c soft) few
        (data.mask c) (fun a => (data.port c soft a).fst) (data.five c soft) (data.pivotInside c soft)
      have retention : (3*N)*7 ≤ 5*(∑ f, (keptAt c f).card) := by
        simpa only [keptAt,dite_eq_left soft] using localBudget
      rw [seven,data.softCredit c soft,mul_zero,add_zero]
      exact retention.trans (Nat.le_add_right _ _)
    · have eq : ∀ f : Ω, keptAt c f = data.mask c (f c) := fun f => dite_eq_right soft
      simp only [eq]
      have localBudget := data.passiveBudget c soft
      let k := data.choices c
      have uniform : (∑ f : Ω, (data.mask c (f c)).card)*k = N*(∑ a, (data.mask c a).card) := by
        have cardA : Fintype.card (A c) = k := Fintype.card_fin _
        rw [← cardA]
        exact sum_coordinate_score_mul (A := A) c (fun a => (data.mask c a).card)
      apply Nat.le_of_mul_le_mul_right _ (data.positive c)
      calc
        _ = N*((3*k)*targetSize c + k*data.credit c) := by ring
        _ ≤ N*(5*(∑ a, (data.mask c a).card) + k*deficit c) :=
          Nat.mul_le_mul_left _ localBudget
        _ = (5*(∑ f : Ω, (data.mask c (f c)).card) + N*deficit c)*k := by
          rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm N 5,Nat.mul_assoc,← uniform]
          ring
  obtain ⟨best,mass⟩ := exists_assignment_retains_three_fifths_of_component_credits
    targetSize (fun c f => (keptAt c f).card) data.credit deficit covered budgets
  let kept := (univ : Finset C).biUnion (fun c => keptAt c best)
  have membership (x : V) : x ∈ kept ↔ x ∈ keptAt (G.connectedComponentMk x) best := by
    constructor
    · intro on
      obtain ⟨c,_,inside⟩ := mem_biUnion.mp on
      have eq := data.inside c (best c) x (enlarged c best inside)
      exact eq.symm ▸ inside
    · intro on
      exact mem_biUnion.mpr ⟨_,mem_univ _,on⟩
  have keepCard : kept.card = ∑ c : C, (keptAt c best).card := by
    apply card_biUnion
    intro a _ b _ apart
    apply Finset.disjoint_left.mpr
    intro x onA onB
    exact apart ((data.inside a _ _ (enlarged a best onA)).symm.trans
      (data.inside b _ _ (enlarged b best onB)))
  refine ⟨kept, ?_, ?_⟩
  · rwa [← keepCard] at mass
  intro d e same left rightD rightE mateFD mateSD mateFE mateSE
  by_contra different
  let c := component d
  have compEnd (a : G.Dart) : G.connectedComponentMk a.snd = component a :=
    ConnectedComponent.connectedComponentMk_eq_of_adj a.adj.symm
  have cE : component e = c := congrArg G.connectedComponentMk same.symm
  have start : d.fst ∈ keptAt c best := (membership _).mp left
  have endD : d.snd ∈ keptAt c best := by
    change d.snd ∈ keptAt (component d) best
    rw [← compEnd d]
    exact (membership _).mp rightD
  have endE : e.snd ∈ keptAt c best := ((compEnd e).trans cE) ▸ (membership _).mp rightE
  obtain ⟨isSoft,pick⟩ := data.conflict c (best c) d e same different
    (enlarged c best start) (enlarged c best endD) (enlarged c best endE)
  have contradictionFrom (f : G.Dart)
      (portEq : data.port c isSoft (best c) = f)
      (leftOn : (mate f).fst ∈ kept) (rightOn : (mate f).snd ∈ kept)
      (sourceEq : d.fst = f.fst) : False := by
    have a := enlarged _ best ((membership _).mp leftOn)
    have b := enlarged _ best (compEnd (mate f) ▸ (membership _).mp rightOn)
    have fired : best (other c isSoft (best c)) ∈ good c isSoft (best c) := by
      let active (p : G.Dart) :=
        (mate p).fst ∈ data.mask (component (mate p)) (best (component (mate p))) ∧
        (mate p).snd ∈ data.mask (component (mate p)) (best (component (mate p)))
      simp only [good,mem_filter,mem_univ,true_and,other]
      change active (data.port c isSoft (best c))
      rw [portEq]
      exact ⟨a,b⟩
    have erased : d.fst ∈ (data.mask c (best c)).erase (data.port c isSoft (best c)).fst := by
      simpa only [keptAt,dite_eq_left isSoft,ite_eq_left fired] using start
    exact (mem_erase.mp erased).1 (sourceEq.trans (congrArg (fun d : G.Dart => d.fst) portEq).symm)
  exact pick.elim (fun on => contradictionFrom d on mateFD mateSD rfl)
    (fun on => contradictionFrom e on mateFE mateSE same)

/-- Assemble the local masks and remove marked pivots when their
reciprocal edges survive the initial choices. Every remaining vertex
has at most one retained edge with a retained reciprocal edge. -/
theorem exists_large_reciprocal_degree_one_selection_of_credits (mate : G.Dart → G.Dart)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (data : BudgetedReciprocalComponentPhases G mate) :
    ∃ kept : Finset V, 3*Fintype.card V ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd := by
  have total : Fintype.card V = ∑ c : G.ConnectedComponent, phaseComponentSize c := by
    simpa only [card_univ, phaseComponentSize, ConnectedComponent.mem_supp_iff] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset G.ConnectedComponent))
        (f := G.connectedComponentMk) (fun _ _ => mem_univ _))
  rw [total]
  exact exists_large_reciprocal_degree_one_selection_of_credits_for_target mate phaseComponentSize separate { data with }

/-- Assemble the local masks and remove marked pivots when their
reciprocal edges survive the initial choices. Every remaining vertex
has at most one retained edge with a retained reciprocal edge. -/
theorem exists_large_reciprocal_degree_one_selection (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (data : ReciprocalComponentPhases G mate) :
    ∃ kept : Finset V, 3*Fintype.card V ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd := by
  classical
  let pair : Finset G.ConnectedComponent := univ.filter fun c => phaseComponentSize c = 2
  let credit (c : G.ConnectedComponent) := 4*(if phaseComponentSize c = 2 then 1 else 0)
  have injects : data.charged.card ≤ pair.card :=
    reciprocal_component_charge_card_le mate involution reverses data.charged
      data.chargeDart data.chargeSource data.chargeTarget
  have enough : data.charged.card ≤ ∑ c, credit c := by
    have count : (∑ c, credit c) = 4*pair.card := by
      rw [← mul_sum]
      simp [pair]
    omega
  apply exists_large_reciprocal_degree_one_selection_of_credits mate separate
  refine { choices := data.choices
           positive := data.positive
           mask := data.mask
           inside := data.inside
           soft := data.soft
           charged := data.charged
           port := data.port
           softSize := data.softSize
           five := data.five
           pivotInside := data.pivotInside
           credit := credit
           softCredit := fun c on => by simp [credit,data.softSize c on]
           covered := enough
           passiveBudget := ?_
           softPortProbability := fun c h a =>
             data.edgeProbability _ (data.softSeparate c h a)
           conflict := data.conflict }
  intro c on
  have rearrange : data.choices c * credit c =
      (4 * data.choices c) * (if phaseComponentSize c = 2 then 1 else 0) := by
    dsimp [credit]
    ring
  rw [rearrange]
  exact data.passiveBudget c on

end OnlineReachabilityPreservers
