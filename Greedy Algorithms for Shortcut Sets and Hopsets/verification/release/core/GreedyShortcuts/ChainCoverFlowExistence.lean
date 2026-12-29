import GreedyShortcuts.ChainCoverFlowReduction
import GreedyShortcuts.ChainCoverFlowCheck
import GreedyShortcuts.ChainCoverFlowResidual

/-! Mathematical existence of an optimum and a disjoint extraction. The
existence proof may use the full unit-path decomposition. -/
namespace GreedyShortcuts.ChainCoverFlow

open DirectedPaths CanonicalSegments ChainUnion ChainCover Finset SimpleGraph
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {k : ℕ}

omit [Fintype V] in
private theorem support_of_traverse_head {s t x y : Vertex V} (p : DWalk s t)
    (h : 0 < traverse p x y) : y ∈ p.support := by
  induction p with
  | nil => simp [traverse] at h
  | @cons s u t _ q ih =>
    by_cases he : x=s ∧ y=u
    · exact List.mem_cons_of_mem _ (he.2 ▸ q.start_mem_support)
    · exact List.mem_cons_of_mem _ (ih (by simpa [traverse,he] using h))

omit [Fintype V] in
private theorem positive_traverse_of_mem {s t x : Vertex V} (p : DWalk s t)
    (hx : x ∈ p.support) (hp : 0 < p.length) :
    ∃ y, 0 < traverse p x y ∨ 0 < traverse p y x := by
  induction p with
  | nil => simp at hp
  | @cons s u t h q ih =>
    by_cases hs : x=s
    · subst x
      exact ⟨u,Or.inl (by simp [traverse])⟩
    by_cases hu : x=u
    · subst x
      exact ⟨s,Or.inr (by simp [traverse])⟩
    have hqx := (List.mem_cons.mp hx).resolve_left hs
    have hql : 0 < q.length := by cases q <;> simp_all
    obtain ⟨y,hy | hy⟩ := ih hqx hql
    · exact ⟨y,Or.inl (hy.trans_le (Nat.le_add_left _ _))⟩
    · exact ⟨y,Or.inr (hy.trans_le (Nat.le_add_left _ _))⟩

namespace Flow

theorem extraction_nonempty (f : Flow G k k) (h : f.EncodesUnitPaths) : Nonempty (Extraction f) := by
  classical
  obtain ⟨P,hP,hamount⟩ := h
  let seen (x : Vertex V) := ∃ i, x ∈ (P i).support
  have hseen (x : Vertex V) : seen x ↔ f.supportVertex x := by
    constructor
    · rintro ⟨i,hi⟩
      have hlen : 0 < (P i).length := by
        by_contra hn
        have he : (Vertex.source : Vertex V) = Vertex.sink := (P i).eq_of_length_eq_zero (by omega)
        cases he
      obtain ⟨y,hy | hy⟩ := positive_traverse_of_mem (P i) hi hlen
      · refine ⟨y,Or.inl ?_⟩
        rw [supportEdge,hamount]
        exact hy.trans_le (Finset.single_le_sum (f := fun j => traverse (P j) x y)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      · refine ⟨y,Or.inr ?_⟩
        rw [supportEdge,hamount]
        exact hy.trans_le (Finset.single_le_sum (f := fun j => traverse (P j) y x)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    · rintro ⟨y,hy | hy⟩
      · simp only [supportEdge,hamount] at hy
        by_contra hn
        rw [Finset.sum_eq_zero (fun i _ => traverse_eq_zero_of_not_mem (fun hi => hn ⟨i,hi⟩))] at hy
        omega
      · simp only [supportEdge,hamount] at hy
        by_contra hn
        rw [Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_not_pos
          (fun hi => hn ⟨i,support_of_traverse_head (P i) hi⟩))] at hy
        omega
  let owned (i : Fin k) : Finset (Vertex V) := univ.filter (fun x => ∃ hx : seen x, hx.choose = i)
  have howner (i : Fin k) (x : Vertex V) : x ∈ owned i ↔ ∃ hx : seen x, hx.choose = i := by
    simp [owned]
  have hsub (i : Fin k) : owned i ⊆ (P i).support.toFinset := by
    intro x hx
    obtain ⟨hseenx,hi⟩ := (howner i x).mp hx
    exact List.mem_toFinset.mpr (hi ▸ hseenx.choose_spec)
  have families (i : Fin k) : ∃ C : Chain f.supportEdge, C.support = owned i := by
    have hc : (owned i).card ≤ ((P i).support.toFinset ∩ owned i).card :=
      Finset.card_le_card (fun _ hx => Finset.mem_inter.mpr ⟨hsub i hx,hx⟩)
    obtain ⟨c,hc⟩ := UniformChainPacking.extract_chain (P i) (hP i).2 (hP i).1 (owned i) _ hc
    exact ⟨c.chain,Finset.eq_of_subset_of_card_le hc (by rw [Chain.support_card]; exact le_rfl)⟩
  choose C hC using families
  refine ⟨⟨C,?_,?_⟩⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    rw [hC] at hi hj
    obtain ⟨hxi,he⟩ := (howner i x).mp hi
    obtain ⟨hxj,hf⟩ := (howner j x).mp hj
    exact hij (he.symm.trans hf)
  · intro x
    rw [← hseen x]
    simp only [coveredVertices,Finset.mem_biUnion,Finset.mem_univ,true_and,hC,howner]
    exact ⟨fun ⟨_,hx,_⟩ => hx,fun hx => ⟨hx.choose,hx,rfl⟩⟩

theorem optimum_exists (hG : Acyclic G) (k : ℕ) : ∃ f : Flow G k k, f.IsMinCost := by
  classical
  let empty : Fin k → Chain G := fun _ => ⟨0,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  have hdisj : Pairwise (fun i j => Disjoint (empty i).support (empty j).support) := by
    intro i j _
    simp [Chain.support,empty]
  obtain ⟨g,_⟩ := exists_flow_of_disjoint_chains hG empty hdisj
  let scores := (Finset.range (Fintype.card V+1)).filter (fun c => ∃ f : Flow G k k, f.marked.card = c)
  have hscore (f : Flow G k k) : f.marked.card ∈ scores :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)),f,rfl⟩
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image scores id ⟨_,hscore g⟩
  obtain ⟨f,hf⟩ := (Finset.mem_filter.mp hc).2
  refine ⟨f,fun f' => ?_⟩
  have hle := hmax f'.marked.card (hscore f')
  change f'.marked.card ≤ c at hle
  rw [f.totalCost_eq_neg_marked,f'.totalCost_eq_neg_marked,hf]
  exact neg_le_neg (by exact_mod_cast hle)

end Flow

/-- Every integral optimum has an accepted certificate using its exact
amounts and prices of magnitude at most the split vertex count. -/
theorem optimum_has_packed_certificate {n cap value : ℕ} {G : Fin n → Fin n → Prop}
    (hG : Acyclic G) (f : Flow G cap value) (hf : f.IsMinCost)
    (edges : List (Fin n × Fin n)) (hedges : edges.Nodup) (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    ∃ price : Vector ℤ (4*n+2),
      (∀ i : Fin (4*n+2), -((4*n+2 : ℕ) : ℤ) ≤ price[i.val] ∧ price[i.val] ≤ 0) ∧
      SparseCertificate.checkPacked cap value price edges
        ((arcs cap (List.finRange n) edges).map (fun a => f.amount a.tail a.head)) = true := by
  obtain ⟨π,hπ,hbound⟩ := f.exists_bounded_prices hG hf
  refine ⟨SparseCertificate.packedPrices π,?_,SparseCertificate.checkPacked_complete f π hπ edges hedges he⟩
  intro i
  rw [SparseCertificate.read_packedPrices]
  simpa only [vertex_count,Fintype.card_fin] using hbound ((Equiv.ofBijective _ (compactIndex_bijective n)).symm i)

/-- The verified certificate suffices for the mathematical cover guarantee
without a solver or extraction hypothesis. -/
theorem cover_of_packed_certificate {n k : ℕ} {G : Fin n → Fin n → Prop}
    (hG : Acyclic G) (hk : 0<k) (price : Vector ℤ (4*n+2))
    (edges : List (Fin n × Fin n)) (values : List ℕ)
    (hedges : edges.Nodup) (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v)
    (hc : SparseCertificate.checkPacked k k price edges values = true) :
    ∃ C : Fin k → Chain G, Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
      ∀ (s t : Fin n) (p : DWalk s t), Allowed G p →
        (p.support.toFinset \ coveredVertices C).card ≤ n / k := by
  obtain ⟨f,_,hf⟩ := SparseCertificate.checkPacked_sound price edges values hedges he hc
  obtain ⟨X⟩ := f.extraction_nonempty (f.encodesUnitPaths hG)
  exact ⟨X.output,X.output_disjoint,fun _ _ p hp => by
    simpa only [Fintype.card_fin] using optimum_cover hG hk hf X p hp⟩

end GreedyShortcuts.ChainCoverFlow
