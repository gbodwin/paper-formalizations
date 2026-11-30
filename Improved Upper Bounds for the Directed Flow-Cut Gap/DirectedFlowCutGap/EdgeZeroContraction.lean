import DirectedFlowCutGap.EdgeModel

/-! Contract groups that have zero-length walks in both directions.
A projected arc has the least weight of its actual original lifts. -/
namespace DirectedFlowCutGap.EdgeZeroContraction

noncomputable section
open scoped BigOperators NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {V : Type*}

structure Partition (G : Digraph V) (w : V × V → ℝ≥0) where
  representative : V → V
  zeroWalk : ∀ u v, representative u=representative v →
    ∃ p : DirectedWalk G u v, p.edgeWeight w=0

namespace Partition

variable [Fintype V] {G : Digraph V} {w : V × V → ℝ≥0}

omit [Fintype V] in
def project (P : Partition G w) (edge : V × V) : V × V :=
  (P.representative edge.1,P.representative edge.2)

def fiber (P : Partition G w) (edge : V × V) : Finset (V × V) :=
  (graphEdges G).filter fun e => P.project e=edge

theorem mem_fiber (P : Partition G w) (e p : V × V) :
    e ∈ P.fiber p ↔ G.Adj e.1 e.2 ∧ P.project e=p := by
  simp only [fiber,Finset.mem_filter,mem_graphEdges]

def graph (P : Partition G w) : Digraph V where
  Adj u v := u≠v ∧ (P.fiber (u,v)).Nonempty

def weight (P : Partition G w) (e : V × V) : ℝ≥0 :=
  if found : (P.fiber e).Nonempty then (P.fiber e).inf' found w else 0

theorem weight_le_of_arc (P : Partition G w) (e : V × V) (arc : G.Adj e.1 e.2) :
    P.weight (P.project e)≤w e := by
  have mem := (P.mem_fiber e (P.project e)).mpr ⟨arc,rfl⟩
  rw [weight,dite_eq_left ⟨e,mem⟩]
  exact Finset.inf'_le w mem

theorem exists_minimum (P : Partition G w) {s t : V} (arc : P.graph.Adj s t) :
    ∃ e : V × V, G.Adj e.1 e.2 ∧ P.project e=(s,t) ∧ P.weight (s,t)=w e := by
  obtain ⟨e,mem,minimum⟩ := Finset.exists_mem_eq_inf' arc.2 w
  obtain ⟨old,projected⟩ := (P.mem_fiber e (s,t)).mp mem
  exact ⟨e,old,projected,by simpa only [weight,dite_eq_left arc.2] using minimum⟩

theorem total_le (P : Partition G w) : totalEdgeWeight P.graph P.weight≤totalEdgeWeight G w := by
  unfold totalEdgeWeight
  calc
    _ ≤ ∑ e ∈ graphEdges P.graph, ∑ f ∈ P.fiber e, w f := by
      apply Finset.sum_le_sum
      rintro ⟨s,t⟩ mem
      obtain ⟨e,arc,label,price⟩ := P.exists_minimum ((mem_graphEdges P.graph (s,t)).mp mem)
      rw [price]
      exact Finset.single_le_sum (fun f _ => show 0≤w f from zero_le) ((P.mem_fiber e (s,t)).mpr ⟨arc,label⟩)
    _ ≤ ∑ e, ∑ f ∈ P.fiber e, w f := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      simp only [fiber,Finset.sum_fiberwise_eq_sum_filter,Finset.mem_univ,Finset.filter_true]

theorem liftWalk (P : Partition G w) {s t : V} (path : DirectedWalk P.graph s t)
    (a b : V) (start : P.representative a=s) (finish : P.representative b=t) :
    ∃ q : DirectedWalk G a b, q.edgeWeight w=path.edgeWeight P.weight := by
  induction path generalizing a b with
  | refl s =>
    obtain ⟨q,zero⟩ := P.zeroWalk a b (start.trans finish.symm)
    exact ⟨q,zero⟩
  | @cons s u t arc tail ih =>
    obtain ⟨⟨x,y⟩,original,projected,price⟩ := P.exists_minimum arc
    have hx : P.representative x=s := congrArg Prod.fst projected
    have hy : P.representative y=u := congrArg Prod.snd projected
    obtain ⟨first,zero⟩ := P.zeroWalk a x (start.trans hx.symm)
    obtain ⟨rest,rest_weight⟩ := ih y b hy finish
    refine ⟨first.append (.cons original rest),?_⟩
    rw [DirectedWalk.append_edgeWeight,zero,zero_add]
    simp only [DirectedWalk.edgeWeight,rest_weight,price]

theorem projectWalk_le (P : Partition G w) {s t : V} (path : DirectedWalk G s t) :
    ∃ q : DirectedWalk P.graph (P.representative s) (P.representative t),
      q.edgeWeight P.weight≤path.edgeWeight w := by
  induction path with
  | refl => exact ⟨.refl _,le_rfl⟩
  | @cons s u t arc tail ih =>
    obtain ⟨rest,paid⟩ := ih
    by_cases same : P.representative s=P.representative u
    · let short : DirectedWalk P.graph (P.representative s) (P.representative t) := same.symm ▸ rest
      have unchanged : short.edgeWeight P.weight=rest.edgeWeight P.weight := by
        unfold short
        generalize h : P.representative s = a at same
        cases same
        rfl
      refine ⟨short,?_⟩
      rw [unchanged]
      exact paid.trans (le_add_of_nonneg_left (show (0 : ℝ≥0)≤w (s,u) from zero_le))
    · have here := (P.mem_fiber (s,u) (P.project (s,u))).mpr ⟨arc,rfl⟩
      exact ⟨.cons ⟨same,⟨(s,u),here⟩⟩ rest,add_le_add (P.weight_le_of_arc (s,u) arc) paid⟩

theorem distance_project [DecidableEq V] (P : Partition G w) (s t : V) :
    edgeDistance P.graph P.weight (P.representative s) (P.representative t)=edgeDistance G w s t := by
  apply le_antisymm
  · apply (le_edgeDistance_iff_all_walks ..).mpr
    intro path
    obtain ⟨short,within⟩ := P.projectWalk_le path
    exact (edgeDistance_le_walk_weight _ short).trans (ENNReal.coe_le_coe.mpr within)
  · apply (le_edgeDistance_iff_all_walks ..).mpr
    intro path
    obtain ⟨lifted,same⟩ := P.liftWalk path s t rfl rfl
    rw [← same]
    exact edgeDistance_le_walk_weight _ lifted

theorem threshold_project [DecidableEq V] (P : Partition G w) {s t : V}
    (demand : (s,t) ∈ edgeThresholdDemands G w) :
    (P.representative s,P.representative t) ∈ edgeThresholdDemands P.graph P.weight := by
  change (1 : ℝ≥0∞)≤edgeDistance P.graph P.weight (P.representative s) (P.representative t)
  rw [P.distance_project]
  exact demand

def pullback (P : Partition G w) (X : Finset (V × V)) : Finset (V × V) :=
  (graphEdges G).filter fun e => P.project e∈X

theorem mem_pullback (P : Partition G w) (X : Finset (V × V)) (e : V × V) :
    e∈P.pullback X ↔ G.Adj e.1 e.2 ∧ P.project e∈X := by
  simp only [pullback,Finset.mem_filter,mem_graphEdges]

theorem pullback_subset (P : Partition G w) (X : Finset (V × V)) :
    P.pullback X ⊆ graphEdges G := Finset.filter_subset _ _

private def projectWalk (P : Partition G w) (X : Finset (V × V)) {s t : V}
    (path : DirectedWalk (edgeDeletedGraph G (P.pullback X)) s t) :
    DirectedWalk (edgeDeletedGraph P.graph X) (P.representative s) (P.representative t) := by
  induction path with
  | refl => exact .refl _
  | @cons a b t arc tail ih =>
    by_cases within : P.representative a=P.representative b
    · exact within.symm ▸ ih
    · let e := (a,b)
      have present := (P.mem_fiber e (P.project e)).mpr ⟨arc.1,rfl⟩
      have kept : P.project e ∉ X := fun selected => arc.2 ((P.mem_pullback X e).mpr ⟨arc.1,selected⟩)
      exact .cons ⟨⟨within,⟨e,present⟩⟩,kept⟩ ih

theorem pullback_cut [DecidableEq V] (P : Partition G w) (X : Finset (V × V))
    (valid : IsIntegralEdgeCut P.graph X (edgeThresholdDemands P.graph P.weight)) :
    IsIntegralEdgeCut G (P.pullback X) (edgeThresholdDemands G w) := by
  intro s t demanded
  have hit := valid (P.representative s) (P.representative t) (P.threshold_project demanded)
  rw [edgeCutsPair_iff_no_deleted_walk] at hit ⊢
  rintro ⟨path⟩
  exact hit ⟨P.projectWalk X path⟩

end Partition

private def zeroSetoid (G : Digraph V) (w : V × V → ℝ≥0) : Setoid V where
  r s t := (∃ p : DirectedWalk G s t, p.edgeWeight w=0) ∧ (∃ q : DirectedWalk G t s, q.edgeWeight w=0)
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro v
      exact ⟨⟨.refl v,rfl⟩,⟨.refl v,rfl⟩⟩
    · intro s t same
      exact ⟨same.2,same.1⟩
    · rintro s u t ⟨⟨a,az⟩,⟨b,bz⟩⟩ ⟨⟨c,cz⟩,⟨d,dz⟩⟩
      exact ⟨⟨a.append c,by rw [DirectedWalk.append_edgeWeight,az,cz,zero_add]⟩,
        ⟨d.append b,by rw [DirectedWalk.append_edgeWeight,dz,bz,zero_add]⟩⟩

/-- One original representative per class connected by mutual zero walks. -/
def canonical (G : Digraph V) (w : V × V → ℝ≥0) : Partition G w where
  representative u := Quotient.out (Quotient.mk (zeroSetoid G w) u)
  zeroWalk u v same := by
    have exactRep := congrArg (Quotient.mk (zeroSetoid G w)) same
    rw [Quotient.out_eq,Quotient.out_eq] at exactRep
    exact (Quotient.exact exactRep).1

theorem canonical_same_iff (G : Digraph V) (w : V × V → ℝ≥0) (s t : V) :
    (canonical G w).representative s=(canonical G w).representative t ↔
      (∃ p : DirectedWalk G s t, p.edgeWeight w=0) ∧
      (∃ q : DirectedWalk G t s, q.edgeWeight w=0) := by
  constructor
  · intro same
    exact ⟨(canonical G w).zeroWalk s t same,(canonical G w).zeroWalk t s same.symm⟩
  · intro ways
    change Quotient.out (Quotient.mk (zeroSetoid G w) s)=Quotient.out (Quotient.mk (zeroSetoid G w) t)
    exact congrArg Quotient.out (Quotient.sound ways)

end
end DirectedFlowCutGap.EdgeZeroContraction
