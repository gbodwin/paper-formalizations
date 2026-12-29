import PathDiscrepancy.Intervals
import PathDiscrepancy.Splice
/-! Sections 5.2 and 5.3. Unique shortest paths have contiguous common
intervals in undirected graphs and directed graphs with a topological order. -/
namespace PathDiscrepancy.Ordered
open Finset
universe u
variable {V : Type u} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {p q : List V} {x y : V}

theorem symmetric_match (h : Geodesic a w p) (g : Geodesic a w q)
    (sym : ∀ u v, a u v → a v u) (ws : ∀ u v, w u v = w v u) : Compatible p q := by
  intro c d u v pc qd e f
  have hc := h.infix pc
  have hd := g.infix qd
  rcases f with f|f
  · exact .inl (hc.eq hd e.1 e.2 f.1 f.2)
  exact .inr (hc.eq (hd.rev sym ws) e.1 e.2
    (by rw [List.head?_reverse,f.2]) (by rw [List.getLast?_reverse,f.1]))

theorem ordered_ends (l : V → ℕ) (inc : ∀ u v, a u v → l u < l v)
    (chain : p.IsChain a) (e : Ends p x y) : x = y ∨ l x < l y := by
  let _ : IsTrans V (fun x y => l x < l y) := ⟨fun _ _ _ h k => lt_trans h k⟩
  have seq : p.IsChain (fun u v => l u < l v) := chain.imp (fun {_ _} h => inc _ _ h)
  have pair := List.isChain_iff_pairwise.mp seq
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp e.1
  have last : y ∈ x::t := by
    obtain ⟨d,h⟩ := List.getLast?_eq_some_iff.mp e.2
    rw [h]
    simp
  rcases List.mem_cons.mp last with eq|m
  · exact .inl eq.symm
  exact .inr ((List.pairwise_cons.mp pair).1 _ m)

theorem dag_match (h : Geodesic a w p) (g : Geodesic a w q)
    (l : V → ℕ) (inc : ∀ u v, a u v → l u < l v) : Compatible p q := by
  intro c d u v pc qd e f
  have hc := h.infix pc
  have hd := g.infix qd
  left
  rcases f with f|f
  · exact hc.eq hd e.1 e.2 f.1 f.2
  have same : u = v := by
    rcases ordered_ends l inc hc.chain e with eq|lt
    · exact eq
    rcases ordered_ends l inc hd.chain f with eq|gt
    · exact eq.symm
    exact (lt.not_ge gt.le).elim
  subst v
  exact hc.eq hd e.1 e.2 f.1 f.2

omit [IsStrictOrderedRing R] in
theorem dag_geodesic (l : V → ℕ) (inc : ∀ u v, a u v → l u < l v)
    (h : uniqueSimple a w x y p) : Geodesic a w p := by
  refine ⟨h.1.2.2,h.2.1,?_⟩
  intro s t hs ht q hq ne
  have e := Option.some.inj (hs.symm.trans h.1.1)
  have f := Option.some.inj (ht.symm.trans h.1.2.1)
  subst s t
  exact h.2.2 _ hq (increasing_nodup l _ (hq.2.2.imp (fun {_ _} k => inc _ _ k))) ne

variable [DecidableEq V] {P : Finset (List V)}

omit [IsStrictOrderedRing R] in
theorem common (paths : ∀ p ∈ P, Geodesic a w p)
    (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q) : Undirected P :=
  ⟨⟨fun _ hp => (paths _ hp).simple,fun p hp q hq =>
    (shared (paths _ hq).simple (comp p hp q hq)).1⟩,
    fun p hp q hq => (shared (paths _ hq).simple (comp p hp q hq)).2⟩

theorem undirected_graph (tail : SignTail.{u}) (sym : ∀ u v, a u v → a v u)
    (ws : ∀ u v, w u v = w v u) (paths : ∀ p ∈ P, Geodesic a w p)
    (U : Finset V) (sub : ∀ q ∈ P, q.toFinset ⊆ U)
    (k r : ℕ) (pos : 0 < k) (size : U.card ≤ k*k) (enough : 2*P.card < 2^r) :
    (∀ Y ⊆ U, ∃ c : V → Bool, ∀ p ∈ P,
      (linearAnswer Y p.toFinset c).natAbs^2 ≤ 4*k*r) ∧
    (∀ Y ⊆ Edges.ground P, ∃ c : Sym2 V → Bool, ∀ q ∈ P,
      (linearAnswer Y (Edges.row q) c).natAbs^2 ≤ 8*k*r) := by
  have hc := common paths (fun _ hp _ hq => symmetric_match (paths _ hp) (paths _ hq) sym ws)
  exact ⟨vertex_five_two tail _ hc.1 U k r pos size enough,
    Edges.edge_five_six tail _ hc U sub k r pos size enough⟩

end PathDiscrepancy.Ordered
