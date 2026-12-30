import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
set_option autoImplicit false
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Mixed36
variable {V : Type} {G S : SimpleGraph V} {x y u v : V} {t D : ℕ}

def Short (G : SimpleGraph V) (x y : V) (t : ℕ) :=
  ∃ p : G.Walk x y, p.length ≤ t

def SparseCycles (G : SimpleGraph V) (t : ℕ) :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → t+1 < p.length

theorem oldEdges (p : (G ⊔ edge x y).Walk u v) (h : s(x,y) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := by
  intro e he
  have a := p.edges_subset_edgeSet he
  rw [edgeSet_sup,edgeSet_edge] at a
  exact a.elim id fun b => False.elim (h ((show e = s(x,y) from b.1) ▸ he))

/-- Splice a return walk at the unique occurrence of the new edge. -/
theorem splice (p : (G ⊔ edge x y).Walk u v) (tr : p.IsTrail)
    (mem : s(x,y) ∈ p.edges) (q : G.Walk v u) :
    ∃ r : G.Walk x y, r.length+1 = p.length + q.length := by
  induction p with
  | nil => simp at mem
  | @cons a b c h p ih =>
    obtain ⟨hp,hn⟩ := (Walk.isTrail_cons h p).mp tr
    by_cases e : s(x,y) = s(a,b)
    · rw [← e] at hn
      let r := (p.transfer G (oldEdges p hn)).append q
      have eq : r.length = p.length+q.length := by simp [r]
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨r.reverse,by rw [Walk.length_reverse,Walk.length_cons,eq];omega⟩
      · exact ⟨r,by rw [Walk.length_cons,eq];omega⟩
    have g : G.Adj a b := by
      rcases (sup_adj ..).mp h with ha|ha
      · exact ha
      rcases (edge_adj ..).mp ha with ⟨h'|h',_⟩
      · exact (e (by rw [h'.1,h'.2])).elim
      · exact (e (by rw [h'.1,h'.2,Sym2.eq_swap])).elim
    rw [Walk.edges_cons,List.mem_cons] at mem
    obtain ⟨r,hr⟩ := ih hp (mem.resolve_left e) (q.append g.toWalk)
    refine ⟨r,?_⟩
    simp only [Walk.length_append,Adj.toWalk,Walk.length_cons,Walk.length_nil] at hr ⊢
    omega

theorem extend (safe : SparseCycles G t) (far : ¬ Short G x y t) :
    SparseCycles (G ⊔ edge x y) t := by
  intro u p hp
  by_cases e : s(x,y) ∈ p.edges
  · obtain ⟨r,hr⟩ := splice p hp.isTrail e .nil
    rw [Walk.length_nil] at hr
    by_contra! h
    exact far ⟨r,by omega⟩
  have a := safe u (p.transfer G (oldEdges p e)) ((Walk.isCycle_transfer _).mpr hp)
  simpa using a

theorem forced (safe : SparseCycles G t) (sub : S ≤ G)
    (ok : ∀ x y, G.Adj x y → S.Reachable x y ∧ S.dist x y ≤ t) : S = G := by
  refine le_antisymm sub ?_
  intro x y h
  obtain ⟨reach,near⟩ := ok x y h
  obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
  have lift : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    rintro ⟨a,b⟩ hab
    exact sub (p.adj_of_mem_edges hab)
  by_contra no
  have cyc : (Walk.cons h.symm (p.transfer G lift)).IsCycle := by
    apply (Walk.cons_isCycle_iff ..).mpr
    refine ⟨(Walk.isPath_transfer _).mpr (p.isPath_of_length_eq_dist hp),?_⟩
    rw [Walk.edges_transfer]
    exact fun m => no (p.adj_of_mem_edges m).symm
  have a := safe _ _ cyc
  rw [Walk.length_cons, Walk.length_transfer] at a
  omega

variable [Fintype V]
def reach (G : SimpleGraph V) (x : V) (t : ℕ) :=
  univ.filter (fun y => Short G x y t)

theorem growth (small : ∀ x, G.degree x ≤ D) (x : V) (t : ℕ) :
    (reach G x t).card ≤ (D+1)^t := by
  induction t generalizing x with
  | zero =>
    rw [pow_zero,← card_singleton x]
    apply card_le_card
    intro y h
    obtain ⟨p,hp⟩ := (mem_filter.mp h).2
    cases p with
    | nil => simp
    | cons => simp at hp
  | succ i ih =>
    let A := insert x (G.neighborFinset x)
    have ca : A.card ≤ D+1 := (card_insert_le ..).trans (by
      rw [card_neighborFinset_eq_degree];exact Nat.succ_le_succ (small x))
    have sub : reach G x (i+1) ⊆ A.biUnion (fun z => reach G z i) := by
      intro y h
      obtain ⟨p,hp⟩ := (mem_filter.mp h).2
      cases p with
      | nil => exact mem_biUnion.mpr ⟨x,mem_insert_self ..,
          mem_filter.mpr ⟨mem_univ _,.intro .nil (by simp)⟩⟩
      | @cons _ z _ h p =>
        exact mem_biUnion.mpr ⟨z,mem_insert_of_mem ((mem_neighborFinset ..).mpr h),
          mem_filter.mpr ⟨mem_univ _,p,by simpa using hp⟩⟩
    rw [pow_succ']
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ (fun z _ => ih z)).trans
      (Nat.mul_le_mul_right _ ca))

theorem degree_extend (small : ∀ z, G.degree z ≤ D)
    (a : G.degree x < D) (b : G.degree y < D) (z : V) :
    (G ⊔ edge x y).degree z ≤ D := by
  rw [← card_neighborFinset_eq_degree]
  have aux (v : V) (l : G.degree z < D)
      (k : ∀ w, (edge x y).Adj z w → w = v) :
      ((G ⊔ edge x y).neighborFinset z).card ≤ D := by
    refine (card_le_card (t := insert v (G.neighborFinset z)) ?_).trans
      ((card_insert_le ..).trans ?_)
    · intro w hw
      rcases (sup_adj ..).mp ((mem_neighborFinset ..).mp hw) with h|h
      · exact mem_insert_of_mem ((mem_neighborFinset ..).mpr h)
      · exact mem_insert.mpr (Or.inl (k w h))
    · rw [card_neighborFinset_eq_degree]; exact l
  by_cases e : z = x
  · subst z
    apply aux y a
    intro w h
    rw [edge_adj] at h
    grind
  by_cases f : z = y
  · subst z
    apply aux x b
    intro w h
    rw [edge_adj] at h
    grind
  apply le_trans (b := (G.neighborFinset z).card) _ (by
    rw [card_neighborFinset_eq_degree]; exact small z)
  apply card_le_card
  intro w h
  rw [mem_neighborFinset,sup_adj,edge_adj] at h
  exact (mem_neighborFinset ..).mpr (by tauto)

omit [Fintype V] in
theorem degEq (G : SimpleGraph V) (z : V) {a b : Fintype (G.neighborSet z)} :
    @degree V G z a = @degree V G z b := by
  rw [Subsingleton.elim a b]

omit [Fintype V] in
theorem edgesEq (G : SimpleGraph V) {a b : Fintype G.edgeSet} :
    (@edgeFinset V G a).card = (@edgeFinset V G b).card := by
  rw [Subsingleton.elim a b]

theorem dense (V : Type) [Fintype V] (D t : ℕ) (ht : 1 ≤ t)
    (hn : 2*(D+1)^t ≤ Fintype.card V) :
    ∃ G : SimpleGraph V, SparseCycles G t ∧ Fintype.card V * D ≤ 4*G.edgeFinset.card := by
  let pool := (univ : Finset (SimpleGraph V)).filter
    (fun G => SparseCycles G t ∧ ∀ z, G.degree z ≤ D)
  have non : pool.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · intro z p hp
      cases p with
      | nil => simp at hp
      | cons h => exact False.elim h
    · intro z
      rw [← card_neighborFinset_eq_degree]
      simp
  obtain ⟨G,hm,maximal⟩ := exists_max_image pool (fun G => G.edgeFinset.card) non
  obtain ⟨_,safe,small⟩ := mem_filter.mp hm
  let L := univ.filter (fun x => G.degree x < D)
  have cl : L.card ≤ (D+1)^t := by
    rcases L.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    refine (card_le_card ?_).trans (growth small x t)
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra far
    have ne : x ≠ y := by
      rintro rfl
      exact far ⟨.nil,by simp⟩
    have notAdj : ¬G.Adj x y := fun a => far ⟨a.toWalk,ht⟩
    have a := maximal (G ⊔ edge x y) (mem_filter.mpr ⟨mem_univ _,extend safe far,
      fun z => (degEq _ _).trans_le (degree_extend small (mem_filter.mp hx).2 (mem_filter.mp hy).2 z)⟩)
    have eq := card_edgeFinset_sup_edge G notAdj ne
    exact (Nat.not_succ_le_self _) (eq.symm.trans_le ((edgesEq _).trans_le a))
  let U := univ \ L
  have cu : Fintype.card V ≤ 2*U.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ L)
    rw [card_univ] at h
    unfold U
    omega
  have h : U.card*D ≤ 2*G.edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges]
    calc
      _ = ∑ _x ∈ U, D := by simp
      _ ≤ ∑ x ∈ U, G.degree x := by
        apply sum_le_sum
        intro x hx
        exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  refine ⟨G,safe,(Nat.mul_le_mul_right D cu).trans ?_⟩
  rw [Nat.mul_assoc]
  omega
end Mixed36
end
