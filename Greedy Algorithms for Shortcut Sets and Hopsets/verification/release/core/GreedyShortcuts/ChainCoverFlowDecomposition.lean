import GreedyShortcuts.ChainCoverIntegralFlow

/-! Every feasible integral flow in the split DAG encodes a decomposition
into unit paths. This existential decomposition establishes the input
condition of the chain extractor. The fast algorithm does not list these
paths. -/
namespace GreedyShortcuts.ChainCoverFlow.Flow

open DirectedPaths CanonicalSegments SimpleGraph Finset
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {cap value : ℕ}

private theorem some_positive {X : Type*} [Fintype X] (a : X → ℕ)
    (ha : 0 < ∑ x,a x) : ∃ x,0 < a x := by
  classical
  by_contra h
  rw [Finset.sum_eq_zero (fun x _ => Nat.eq_zero_of_not_pos (fun hx => h ⟨x,hx⟩))] at ha
  omega

private theorem positive_sum {X : Type*} [Fintype X] (a : X → ℕ)
    (x : X) (ha : 0 < a x) : 0 < ∑ y,a y := by
  exact ha.trans_le (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ x))

private theorem incoming_of_reachable {X : Type*} [Fintype X] [DecidableEq X]
    {R : X → X → Prop} {s t : X} (h : Reachable R s t) (hne : s ≠ t) : ∃ x,R x t := by
  obtain ⟨p,hp⟩ := h
  induction p with
  | nil => exact False.elim (hne rfl)
  | @cons s u t he q ih =>
    obtain ⟨he',hq⟩ := (allowed_cons _ he q).mp hp
    by_cases hu : u=t
    · exact ⟨s,hu ▸ he'⟩
    · exact ih hu hq

theorem support_path (hG : Acyclic G) (f : Flow G cap value) (hv : 0 < value) :
    Reachable f.supportEdge .source .sink := by
  classical
  let R := (univ : Finset (Vertex V)).filter (Reachable f.supportEdge .source)
  have hsource : Vertex.source ∈ R :=
    mem_filter.mpr ⟨mem_univ _,reachable_refl _ _⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image R (rank G) ⟨_,hsource⟩
  have hreach := (mem_filter.mp hx).2
  by_cases ht : x = Vertex.sink
  · exact ht ▸ hreach
  have hout : 0 < ∑ y,f.amount x y := by
    by_cases hs : x = Vertex.source
    · subst x
      rwa [f.source_outflow]
    · obtain ⟨y,hy⟩ := incoming_of_reachable hreach (Ne.symm hs)
      have hb := f.balance x
      rw [ite_eq_right ht,ite_eq_right hs,add_zero,add_zero] at hb
      rw [hb]
      exact positive_sum (fun y => f.amount y x) y hy
  obtain ⟨y,hy⟩ := some_positive _ hout
  have hyR : y∈R := mem_filter.mpr ⟨mem_univ _,
    reachable_trans hreach (reachable_edge hy)⟩
  exact False.elim ((Nat.not_lt_of_ge (hmax y hyR)) (rank_lt_of_edge hG (f.edge_of_positive hy)))

theorem zero_flow_amount (hG : Acyclic G) (f : Flow G cap 0) (x y : Vertex V) :
    f.amount x y = 0 := by
  classical
  by_contra hxy
  let R := (univ : Finset (Vertex V)).filter (fun x => 0 < ∑ y,f.amount x y)
  have hx : x ∈ R := mem_filter.mpr ⟨mem_univ _,positive_sum _ y (Nat.pos_of_ne_zero hxy)⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image R (rank G) ⟨x,hx⟩
  have hb := f.balance u
  simp only [ite_self,add_zero] at hb
  have hout := (mem_filter.mp hu).2
  rw [hb] at hout
  obtain ⟨v,hv⟩ := some_positive _ hout
  have hvR : v∈R := mem_filter.mpr ⟨mem_univ _,positive_sum _ u hv⟩
  exact (Nat.not_lt_of_ge (hmin v hvR)) (rank_lt_of_edge hG (f.edge_of_positive hv))

private theorem traverse_le_amount (hG : Acyclic G) (f : Flow G cap value)
    (p : DWalk (.source : Vertex V) .sink) (hp : Allowed f.supportEdge p) (x y : Vertex V) :
    traverse p x y ≤ f.amount x y := by
  have hlegal := allowed_mono (fun _ _ => f.edge_of_positive) hp
  have hpath := ChainDistance.Context.allowed_isPath (split_acyclic hG) p hlegal
  have hle := traverse_le_one hpath x y
  by_cases hh : 0 < traverse p x y
  · exact hle.trans (traverse_pos_edge hp hh)
  · omega

private def subtractPath (hG : Acyclic G) (f : Flow G cap (value+1))
    (p : DWalk (.source : Vertex V) .sink) (hp : Allowed f.supportEdge p) : Flow G cap value where
  amount x y := f.amount x y-traverse p x y
  bounded x y := (Nat.sub_le _ _).trans (f.bounded x y)
  balance x := by
    have he (x y : Vertex V) := Nat.sub_add_cancel (traverse_le_amount hG f p hp x y)
    have ho : (∑ y,(f.amount x y-traverse p x y))+(∑ y,traverse p x y) = ∑ y,f.amount x y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y _ => he x y)
    have hi : (∑ y,(f.amount y x-traverse p y x))+(∑ y,traverse p y x) = ∑ y,f.amount y x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y _ => he y x)
    have hb := f.balance x
    have hp' := traverse_balance p x
    by_cases hs : x = Vertex.source <;> by_cases ht : x = Vertex.sink
    · simp_all
    · simp only [ite_eq_left hs,ite_eq_right ht] at hb hp' ⊢
      omega
    · simp only [ite_eq_right hs,ite_eq_left ht] at hb hp' ⊢
      omega
    · simp only [ite_eq_right hs,ite_eq_right ht] at hb hp' ⊢
      omega

/-- The arcs carrying positive flow are exactly the union of the unit paths
in a decomposition. The equality includes the full arc multiplicity. -/
theorem exists_unit_decomposition (hG : Acyclic G) (f : Flow G cap value) :
    ∃ P : Fin value → DWalk (.source : Vertex V) .sink,
      (∀ i, Allowed f.supportEdge (P i)) ∧
      ∀ x y, f.amount x y = ∑ i,traverse (P i) x y := by
  induction value with
  | zero =>
    exact ⟨Fin.elim0,fun i => i.elim0,fun x y => by simp [zero_flow_amount hG f x y]⟩
  | succ value ih =>
    obtain ⟨p,hp⟩ := support_path hG f (Nat.succ_pos _)
    let g := subtractPath hG f p hp
    obtain ⟨Q,hQ,he⟩ := ih g
    refine ⟨Fin.cons p Q,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hp
      · rw [Fin.cons_succ]
        exact allowed_mono (fun _ _ hxy => hxy.trans_le (Nat.sub_le _ _)) (hQ j)
    · intro x y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,← he]
      exact (Nat.add_sub_of_le (traverse_le_amount hG f p hp x y)).symm

def EncodesUnitPaths (f : Flow G cap value) : Prop :=
  ∃ P : Fin value → DWalk (.source : Vertex V) .sink,
    (∀ i, (P i).IsPath ∧ Allowed f.supportEdge (P i)) ∧
    ∀ x y, f.amount x y = ∑ i,traverse (P i) x y

theorem encodesUnitPaths (hG : Acyclic G) (f : Flow G cap value) : f.EncodesUnitPaths := by
  obtain ⟨P,hP,he⟩ := f.exists_unit_decomposition hG
  exact ⟨P,fun i => ⟨ChainDistance.Context.allowed_isPath (split_acyclic hG) (P i)
    (allowed_mono (fun _ _ => f.edge_of_positive) (hP i)),hP i⟩,he⟩

end GreedyShortcuts.ChainCoverFlow.Flow
