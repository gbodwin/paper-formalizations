import Units
import QueueWitness

namespace ShortcutRAM.Dense
open GreedyShortcuts DirectedPaths ChainUnion ChainCoverFlow CanonicalSegments ChainCover
open SimpleGraph LinearDistancePreservers.ConsistentTiebreaking
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {k : ℕ}

/-- A decomposition need not be vertex-disjoint. Only the mark arcs must
be charged exactly once. The rest of a unit may follow shared bypasses. -/
structure Rows (f : Flow G k k) where
  units : Fin k → UnitPath V
  valid : ∀ i, Allowed (edge G) (units i)
  tally : ∀ v, f.amount (Vertex.entry v) (Vertex.mark v) =
    ∑ i, ChainCoverFlow.traverse (units i) (Vertex.entry v) (Vertex.mark v)

namespace Rows
variable {f : Flow G k k} (R : Rows f) (ac : Acyclic G)
def family (ac : Acyclic G) (i : Fin k) := row ac (R.units i) (R.valid i)

theorem disjoint (ac : Acyclic G) :
    Pairwise (fun i j => Disjoint (R.family ac i).support (R.family ac j).support) := by
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro v hi hj
  let w (i : Fin k) := ChainCoverFlow.traverse (R.units i) (Vertex.entry v) (Vertex.mark v)
  have wi : 0 < w i := (mem_row _ _ _ _).mp hi
  have wj : 0 < w j := (mem_row _ _ _ _).mp hj
  have cap := f.bounded (Vertex.entry v) (Vertex.mark v)
  rw [capacity_into_mark,R.tally] at cap
  have sm : ∑ z ∈ ({i,j} : Finset (Fin k)), w z ≤ 1 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans cap
  rw [Finset.sum_pair ne] at sm
  omega

theorem covered (ac : Acyclic G) : coveredVertices (R.family ac) = f.marked := by
  ext v
  simp only [coveredVertices,Finset.mem_biUnion,Finset.mem_univ,true_and,
    family,mem_row,Flow.mem_marked,Flow.supportEdge,R.tally]
  constructor
  · rintro ⟨i,h⟩
    exact h.trans_le (Finset.single_le_sum (f:=fun z => ChainCoverFlow.traverse (R.units z) (Vertex.entry v) (Vertex.mark v)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  · intro h
    by_contra bad
    exact (Nat.ne_of_gt h) (Finset.sum_eq_zero (fun i _ =>
      Nat.eq_zero_of_not_pos (fun hi => bad ⟨i,hi⟩)))

theorem length_card (C : Fin k → Chain G) (dis : Pairwise (fun i j =>
    Disjoint (C i).support (C j).support)) :
    (coveredVertices C).card = ∑ i, (C i).length := by
  rw [coveredVertices,Finset.card_biUnion]
  · simp only [Chain.support_card]
  exact fun _ _ _ _ ne => dis ne

theorem maximum (ac : Acyclic G) (price : Vertex V → ℤ) (dual : f.PriceCertificate price)
    (C : Fin k → Chain G) (dis : Pairwise (fun i j =>
    Disjoint (C i).support (C j).support)) :
    (∑ i, (C i).length) ≤ ∑ i,(R.family ac i).length := by
  obtain ⟨g,hg⟩ := exists_flow_of_disjoint_chains ac C dis
  have cmp := f.minCost_of_prices price dual g
  rw [f.totalCost_eq_neg_marked,g.totalCost_eq_neg_marked,hg,← R.covered ac,
    length_card C dis,length_card _ (R.disjoint ac)] at cmp
  omega

noncomputable def context (ac : Acyclic G) : ChainDistance.Context V (Fin k) where
  G := G
  acyclic := ac
  chains := R.family ac
  disjoint := R.disjoint ac
  K := Queue.rate (Fintype.card V)
  witnesses i := Queue.pathWitness _ _ (R.family ac i).length_le

theorem covers (ac : Acyclic G) (hk : 0 < k) (price : Vertex V → ℤ)
    (dual : f.PriceCertificate price) : IsCover (R.context ac) (Fintype.card V/k) := by
  intro s t p hp simple
  have ub := uncovered_bound_of_optimal (R.family ac) ⟨⟨0,hk⟩⟩ (R.disjoint ac)
    (R.maximum ac price dual) p hp simple
  rw [Fintype.card_fin] at ub
  apply (Finset.card_le_card ?_).trans ub
  intro v hv
  obtain ⟨hwalk,hlabel⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_sdiff.mpr ⟨hwalk,?_⟩
  intro hc
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
  change ChainFirst.label (R.family ac) v = none at hlabel
  rw [ChainFirst.label_of_mem _ (R.disjoint ac) hi] at hlabel
  contradiction

theorem exists_rows (f : Flow G k k) (ac : Acyclic G) : Nonempty (Rows f) := by
  obtain ⟨P,hP,tally⟩ := f.exists_unit_decomposition ac
  exact ⟨⟨P,fun i => allowed_mono (fun _ _ => f.edge_of_positive) (hP i),
    fun v => tally (Vertex.entry v) (Vertex.mark v)⟩⟩
end Rows
end ShortcutRAM.Dense
