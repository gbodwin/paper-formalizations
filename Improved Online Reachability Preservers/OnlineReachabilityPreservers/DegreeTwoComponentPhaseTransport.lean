import OnlineReachabilityPreservers.CoupledComponentSelection
import OnlineReachabilityPreservers.DegreeTwoLocalPhaseTemplates

/-! Transport degree-two phase plans to the original component vertices. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The phase masks and their local properties on the original graph. -/
structure ComponentMaskPlan (c : G.ConnectedComponent) where
  count : ℕ
  positive : 0 < count
  mask : Fin count → Finset V
  inside : ∀ a x, x ∈ mask a → G.connectedComponentMk x = c
  soft : Prop
  charged : Prop
  port : soft → Fin count → G.Dart
  softSize : soft → phaseComponentSize c = 7
  five : soft → ∀ a, (mask a).card = 5
  pivotInside : ∀ h a, (port h a).fst ∈ mask a
  passive : ¬soft →
    (3*count)*phaseComponentSize c+(4*count)*(if phaseComponentSize c=2 then 1 else 0) ≤
      5*(∑ a, (mask a).card)+count*(if charged then 1 else 0)
  edgeBound : ∀ (d : G.Dart), G.connectedComponentMk d.fst = c → phaseComponentSize c ≠ 2 →
    7*((univ : Finset (Fin count)).filter (fun a => d.fst ∈ mask a ∧ d.snd ∈ mask a)).card ≤ 3*count
  conflict : ∀ a (d e : G.Dart), d.fst = e.fst → d.snd ≠ e.snd →
    d.fst ∈ mask a → d.snd ∈ mask a → e.snd ∈ mask a →
    ∃ h : soft, port h a = d ∨ port h a = e
/-- The local phase plan on the original graph. -/
structure ComponentPhasePlan (mate : G.Dart → G.Dart) (c : G.ConnectedComponent) where
  count : ℕ
  positive : 0 < count
  mask : Fin count → Finset V
  inside : ∀ a x, x ∈ mask a → G.connectedComponentMk x = c
  soft : Prop
  charged : Prop
  port : soft → Fin count → G.Dart
  softSize : soft → phaseComponentSize c = 7
  five : soft → ∀ a, (mask a).card = 5
  pivotInside : ∀ h a, (port h a).fst ∈ mask a
  softSeparate : ∀ h a, phaseComponentSize (G.connectedComponentMk (mate (port h a)).fst) ≠ 2
  passive : ¬soft →
    (3*count)*phaseComponentSize c+(4*count)*(if phaseComponentSize c=2 then 1 else 0) ≤
      5*(∑ a, (mask a).card)+count*(if charged then 1 else 0)
  edgeBound : ∀ (d : G.Dart), G.connectedComponentMk d.fst = c → phaseComponentSize c ≠ 2 →
    7*((univ : Finset (Fin count)).filter (fun a => d.fst ∈ mask a ∧ d.snd ∈ mask a)).card ≤ 3*count
  conflict : ∀ a (d e : G.Dart), d.fst = e.fst → d.snd ≠ e.snd →
    d.fst ∈ mask a → d.snd ∈ mask a → e.snd ∈ mask a →
    ∃ h : soft, port h a = d ∨ port h a = e
  chargeDart : charged → G.Dart
  chargeSource : ∀ h, G.connectedComponentMk (chargeDart h).fst = c
  chargeTarget : ∀ h, phaseComponentSize (G.connectedComponentMk (mate (chargeDart h)).fst) = 2

variable {c : G.ConnectedComponent}

namespace DegreeTwoComponentModel

/-- Forget the component membership proof in a component coordinate. -/
def vertexEmbedding (model : DegreeTwoComponentModel G c) : Fin model.size ↪ V :=
  model.position.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

/-- Transport an oriented edge through the component coordinates. -/
def transportDart (model : DegreeTwoComponentModel G c) (d : model.graph.Dart) : G.Dart :=
  ⟨(model.vertexEmbedding d.fst,model.vertexEmbedding d.snd), (model.adjacency _ _).mpr d.adj⟩

end DegreeTwoComponentModel

/-- The mask, score and safety statements are invariant under
transport from exact coordinates to the original graph. -/
noncomputable def transportComponentMaskPlan
    (model : DegreeTwoComponentModel G c) {soft charged : Prop} [Decidable charged]
    (plan : CoordinatePhasePlan model.graph soft charged)
    (seven : soft → model.size = 7)
    : ComponentMaskPlan c := by
  classical
  have size : phaseComponentSize c = model.size := model.size_eq_card.symm
  let emb := model.vertexEmbedding
  have coordAdj (x y : Fin model.size) : G.Adj (emb x) (emb y) ↔ model.graph.Adj x y :=
    model.adjacency x y
  have tracked (x : Fin model.size) : G.connectedComponentMk (emb x) = c :=
    (ConnectedComponent.mem_supp_iff c _).mp (model.position x).property
  have represent (x : V) (on : G.connectedComponentMk x = c) :
      ∃ y, emb y = x := by
    let item : ↥c.supp := ⟨x,(ConnectedComponent.mem_supp_iff c x).mpr on⟩
    exact ⟨model.position.symm item, congrArg Subtype.val (model.position.apply_symm_apply item)⟩
  have mapped (a : Fin plan.count) (x : Fin model.size) :
      emb x ∈ (plan.mask a).map emb ↔ x ∈ plan.mask a := by simp
  refine { count := plan.count
           positive := plan.positive
           mask := fun a => (plan.mask a).map emb
           inside := ?_
           soft := soft
           charged := charged
           port := fun h a => model.transportDart (plan.port h a)
           softSize := fun h => size.trans (seven h)
           five := fun h a => by rw [card_map,plan.five h a]
           pivotInside := fun h a => (mapped _ _).mpr (plan.portInside h a)
           passive := ?_
           edgeBound := ?_
           conflict := ?_ }
  · intro a x hit
    obtain ⟨y,_,rfl⟩ := mem_map.mp hit
    exact tracked y
  · intro noSoft
    rw [size]
    simp only [card_map]
    by_cases on : charged
    · simpa only [ite_eq_left on] using plan.passive noSoft
    · simpa only [ite_eq_right on] using plan.passive noSoft
  · intro d loc distinct
    obtain ⟨x,hx⟩ := represent d.fst loc
    obtain ⟨y,hy⟩ := represent d.snd ((ConnectedComponent.connectedComponentMk_eq_of_adj d.adj.symm).trans loc)
    have edge : model.graph.Adj x y := (coordAdj x y).mp (by simpa only [← hx,← hy] using d.adj)
    have same : ((univ : Finset (Fin plan.count)).filter
          (fun a => d.fst ∈ (plan.mask a).map emb ∧ d.snd ∈ (plan.mask a).map emb)) =
        univ.filter (fun a => x ∈ plan.mask a ∧ y ∈ plan.mask a) := by
      ext a
      simp only [mem_filter,← hx,← hy,mapped]
    rw [same]
    exact plan.edgeBound edge (size ▸ distinct)
  · intro a d e center different fa da ea
    obtain ⟨x,onX,hx⟩ := mem_map.mp fa
    obtain ⟨y,onY,hy⟩ := mem_map.mp da
    obtain ⟨z,onZ,hz⟩ := mem_map.mp ea
    have hxE : emb x = e.fst := hx.trans center
    have adjD : model.graph.Adj x y := (coordAdj x y).mp (by simpa only [← hx,← hy] using d.adj)
    have adjE : model.graph.Adj x z := (coordAdj x z).mp (by simpa only [← hxE,← hz] using e.adj)
    have distinct : y ≠ z := fun eq => different (hy.symm.trans ((congrArg emb eq).trans hz))
    obtain ⟨softCase,first,second⟩ := plan.conflict a adjD adjE distinct onX onY onZ
    refine ⟨softCase,?_⟩
    rcases second with left | right
    · exact Or.inl (Dart.ext _ _ (Prod.ext ((congrArg emb first).trans hx) ((congrArg emb left).trans hy)))
    · exact Or.inr (Dart.ext _ _ (Prod.ext ((congrArg emb first).trans hxE) ((congrArg emb right).trans hz)))

/-- Extend the transported masks with the data for two-vertex charges. -/
noncomputable def transportComponentPhasePlan (mate : G.Dart → G.Dart)
    (model : DegreeTwoComponentModel G c) {soft charged : Prop} [Decidable charged]
    (plan : CoordinatePhasePlan model.graph soft charged)
    (seven : soft → model.size = 7)
    (separate : ∀ h a,
      phaseComponentSize (G.connectedComponentMk (mate (model.transportDart (plan.port h a))).fst) ≠ 2)
    (chooseDart : charged → G.Dart)
    (source : ∀ h, G.connectedComponentMk (chooseDart h).fst = c)
    (target : ∀ h, phaseComponentSize (G.connectedComponentMk (mate (chooseDart h)).fst) = 2) :
    ComponentPhasePlan mate c := by
  let masks := transportComponentMaskPlan model plan seven
  exact { count := masks.count
          positive := masks.positive
          mask := masks.mask
          inside := masks.inside
          soft := masks.soft
          charged := masks.charged
          port := masks.port
          softSize := masks.softSize
          five := masks.five
          pivotInside := masks.pivotInside
          softSeparate := separate
          passive := masks.passive
          edgeBound := masks.edgeBound
          conflict := masks.conflict
          chargeDart := chooseDart
          chargeSource := source
          chargeTarget := target }

/-- Choose the phase plan supplied by the component's actual shape.
A seven-cycle is charged exactly when one of its reciprocal edges lies in
a two-vertex component. -/
noncomputable def degreeTwoComponentPhasePlan (mate : G.Dart → G.Dart)
    (model : DegreeTwoComponentModel G c)
    (noSquare : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4) :
    ComponentPhasePlan mate c := by
  classical
  cases model with
  | line n positive loc edges =>
    exact transportComponentPhasePlan mate (.line n positive loc edges)
      (pathCoordinatePhasePlan positive) False.elim (fun h => h.elim)
      False.elim (fun h => h.elim) (fun h => h.elim)
  | ring n loc edges closed =>
    have noFour : n+3 ≠ 4 := by
      obtain ⟨v,walk,cycle,eq⟩ := closed
      exact eq ▸ noSquare walk cycle
    by_cases seven : n = 4
    · subst n
      let chart : DegreeTwoComponentModel G c := .ring 4 loc edges closed
      by_cases charged : ∃ d : G.Dart, G.connectedComponentMk d.fst = c ∧
          phaseComponentSize (G.connectedComponentMk (mate d).fst) = 2
      · let witness := Classical.choose charged
        have facts := Classical.choose_spec charged
        exact transportComponentPhasePlan mate chart
          (cycleCoordinatePhasePlan noFour) False.elim (fun h => h.elim)
          (fun _ => witness) (fun _ => facts.1) (fun _ => facts.2)
      · refine transportComponentPhasePlan mate chart softSevenCoordinatePhasePlan
          (fun _ => rfl) ?_ False.elim (fun h => h.elim) (fun h => h.elim)
        intro h a eq
        apply charged
        let d := softSevenCoordinatePhasePlan.port h a
        exact ⟨chart.transportDart d, (loc d.fst).property, eq⟩
    · let chart : DegreeTwoComponentModel G c := .ring n loc edges closed
      have impossible (h : n+3=7) : False := seven (by omega)
      exact transportComponentPhasePlan mate chart (cycleCoordinatePhasePlan noFour)
        False.elim (fun h => h.elim) (fun h => (impossible h).elim)
        (fun h => (impossible h).elim) (fun h => (impossible h).elim)

/-- Build the simultaneous phase data from the actual components of a
finite square-free graph of maximum degree two. -/
noncomputable def degreeTwoReciprocalComponentPhases (mate : G.Dart → G.Dart)
    (degree : ∀ v, G.degree v ≤ 2)
    (noSquare : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4) :
    ReciprocalComponentPhases G mate := by
  classical
  let plan (c : G.ConnectedComponent) :=
    degreeTwoComponentPhasePlan mate (Classical.choice (degreeTwo_component_model degree c)) noSquare
  let soft := (univ : Finset G.ConnectedComponent).filter fun c => (plan c).soft
  let charged := (univ : Finset G.ConnectedComponent).filter fun c => (plan c).charged
  have soft_iff (c : G.ConnectedComponent) : c ∈ soft ↔ (plan c).soft := by simp [soft]
  have charged_iff (c : G.ConnectedComponent) : c ∈ charged ↔ (plan c).charged := by simp [charged]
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
           softSeparate := fun c on => (plan c).softSeparate ((soft_iff c).mp on)
           passiveBudget := ?_
           edgeProbability := fun d =>
              (plan (G.connectedComponentMk d.fst)).edgeBound d rfl
           conflict := ?_
           chargeDart := fun c on => (plan c).chargeDart ((charged_iff c).mp on)
           chargeSource := fun c on => (plan c).chargeSource ((charged_iff c).mp on)
           chargeTarget := fun c on => (plan c).chargeTarget ((charged_iff c).mp on) }
  · intro c notSoft
    have localBudget := (plan c).passive (fun on => notSoft ((soft_iff c).mpr on))
    simpa only [charged_iff] using localBudget
  · intro c a d e center different onD onDS onES
    obtain ⟨onSoft,onPort⟩ := (plan c).conflict a d e center different onD onDS onES
    exact ⟨(soft_iff c).mpr onSoft,onPort⟩

/-- Every finite square-free graph of maximum degree two with reciprocal
edges in different components has a three-fifths selection in which
each vertex has at most one neighbor connected by a retained reciprocal
edge. -/
theorem degreeTwo_exists_large_reciprocal_degree_one_selection (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (separate : ∀ d, G.connectedComponentMk (mate d).fst ≠ G.connectedComponentMk d.fst)
    (degree : ∀ v, G.degree v ≤ 2)
    (noSquare : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4) :
    ∃ kept : Finset V, 3*Fintype.card V ≤ 5*kept.card ∧
      ∀ d e : G.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  exists_large_reciprocal_degree_one_selection mate involution reverses separate
    (degreeTwoReciprocalComponentPhases mate degree noSquare)

end OnlineReachabilityPreservers
