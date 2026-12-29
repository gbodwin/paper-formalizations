import PathDiscrepancy.Graphs
/-! Topological order prevents both orientations from occurring anywhere
in the DAG. Restricting and signing unordered columns therefore gives the
same answer on actual directed arc columns. -/
namespace PathDiscrepancy.Ordered
open Finset Edges
universe u
variable {V : Type u} [DecidableEq V] {a : V → V → Prop} {P : Finset (List V)}

def arcs (P : Finset (List V)) := P.biUnion fun p => (pairs p).toFinset

theorem arc_increases (l : V → ℕ) (inc : ∀ u v, a u v → l u < l v)
    (walks : ∀ p ∈ P, p.IsChain a) (e : V × V) (h : e ∈ arcs P) :
    l e.1 < l e.2 := by
  obtain ⟨p,hp,mem⟩ := mem_biUnion.mp h
  have chain := (walks p hp).infix ((pair_mem _ _).mp (List.mem_toFinset.mp mem))
  exact inc _ _ (List.isChain_cons_cons.mp chain).1

theorem arc_transfer (l : V → ℕ) (inc : ∀ u v, a u v → l u < l v)
    (walks : ∀ p ∈ P, p.IsChain a) (Y : Finset (V × V)) (sub : Y ⊆ arcs P)
    (p : List V) (hp : p ∈ P) (c : Sym2 V → Bool) :
    linearAnswer Y (pairs p).toFinset (c ∘ key) = linearAnswer (Y.image key) (Edges.row p) c := by
  have rise := arc_increases l inc walks
  have inj : Set.InjOn (@Edges.key V) (↑Y : Set (V × V)) := by
    intro x hx y hy eq
    rcases Sym2.mk_eq_mk_iff.mp eq with e|e
    · exact e
    · have u := rise _ (sub hx)
      rw [e] at u
      exact (u.not_ge (rise _ (sub hy)).le).elim
  rw [linearAnswer,linearAnswer,sum_image inj]
  apply sum_congr rfl
  intro e he
  have iff : key e ∈ Edges.row p ↔ e ∈ (pairs p).toFinset := by
    rw [mem_row,uses,decide_eq_true_eq,List.mem_toFinset]
    refine or_iff_left ?_
    intro back
    have h : e.swap ∈ arcs P := mem_biUnion.mpr ⟨p,hp,List.mem_toFinset.mpr back⟩
    exact (rise _ h).not_ge (rise _ (sub he)).le
  simp only [incidence,iff,Function.comp_apply]

theorem dag_graph {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {w : V → V → R} (tail : SignTail.{u}) (l : V → ℕ) (inc : ∀ u v, a u v → l u < l v)
    (paths : ∀ p ∈ P, ∃ x y, uniqueSimple a w x y p)
    (U : Finset V) (sub : ∀ q ∈ P, q.toFinset ⊆ U)
    (k r : ℕ) (pos : 0 < k) (size : U.card ≤ k*k) (enough : 2*P.card < 2^r) :
    (∀ Y ⊆ U, ∃ c : V → Bool, ∀ p ∈ P,
      (linearAnswer Y p.toFinset c).natAbs^2 ≤ 4*k*r) ∧
    (∀ Y ⊆ arcs P, ∃ c : V × V → Bool, ∀ q ∈ P,
      (linearAnswer Y (pairs q).toFinset c).natAbs^2 ≤ 8*k*r) := by
  have geo : ∀ p ∈ P, Geodesic a w p := by
    intro p hp
    obtain ⟨x,y,h⟩ := paths p hp
    exact dag_geodesic l inc h
  have hc := common geo (fun _ hp _ hq => dag_match (geo _ hp) (geo _ hq) l inc)
  refine ⟨vertex_five_two tail _ hc.1 U k r pos size enough,?_⟩
  intro Y hy
  have inside : Y.image key ⊆ ground P := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨p,hp,mem⟩ := mem_biUnion.mp (hy he)
    exact mem_biUnion.mpr ⟨p,hp,List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨e,List.mem_toFinset.mp mem,rfl⟩)⟩
  obtain ⟨c,bound⟩ := edge_five_six tail _ hc U sub k r pos size enough _ inside
  refine ⟨c ∘ key,fun q hq => ?_⟩
  rw [arc_transfer l inc (fun _ hp => (geo _ hp).chain) Y hy q hq c]
  exact bound q hq

end PathDiscrepancy.Ordered
