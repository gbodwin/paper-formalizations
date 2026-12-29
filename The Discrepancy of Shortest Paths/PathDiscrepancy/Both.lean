import PathDiscrepancy.Complete
/-! Simultaneous all-pairs vertex and edge witnesses in one bipartite graph.
One vertex copy per original column is used in the vertex restriction. -/
namespace PathDiscrepancy.Ordered
open Finset
universe u v
variable {V : Type u} {I : Type v} [DecidableEq V]

theorem vertex_lift (Y : Finset V) (p : List V) (c : V × Bool → Bool) :
    linearAnswer (Y.image fun x => (x,false)) (lift p).toFinset c =
      linearAnswer Y p.toFinset (fun x => c (x,false)) := by
  unfold linearAnswer
  rw [sum_image (by intro x _ y _ e; exact congrArg Prod.fst e)]
  exact sum_congr rfl fun x _ => by simp [incidence,lift]

variable [Fintype V]

def vertexSet (T : V × Bool → V × Bool → List (V × Bool)) (e : (V × Bool) × (V × Bool)) :=
  (T e.1 e.2).toFinset

def edgeSet (T : V × Bool → V × Bool → List (V × Bool)) (e : (V × Bool) × (V × Bool)) :=
  (pairs (T e.1 e.2)).toFinset.image readEdge

variable {P : Finset I} {n B : ℕ} {l : V → ℕ}

theorem two_restrictions (p : I → List V)
    (hard : lowerWitness P univ (fun i => (p i).toFinset) n B)
    (T : V × Bool → V × Bool → List (V × Bool))
    (keep : ∀ i ∈ P, ∃ s t, T (s,false) (t,true) = lift (p i)) (l : V → ℕ) :
    lowerWitness univ univ (vertexSet T) n B ∧
    lowerWitness univ (splitEdges univ univ l) (edgeSet T) n B := by
  constructor
  · obtain ⟨Y,_,hY⟩ := hard
    refine ⟨Y.image (fun x => (x,false)),subset_univ _,?_⟩
    intro c
    obtain ⟨i,hi,lb⟩ := hY (fun x => c (x,false))
    obtain ⟨s,t,e⟩ := keep i hi
    refine ⟨((s,false),(t,true)),mem_univ _,?_⟩
    simpa only [vertexSet,e,vertex_lift] using lb
  · apply (edge_witness p univ l hard).extend _ _ _ (Subset.refl _)
    intro i hi
    obtain ⟨s,t,e⟩ := keep i hi
    exact ⟨((s,false),(t,true)),mem_univ _,by simp only [edgeSet,e]⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure BipartiteResult (V : Type*) [DecidableEq V] [Fintype V]
    (R : Type*) [Field R] [LinearOrder R] (l : V → ℕ) (n B : ℕ) : Prop where
  count : Fintype.card (V × Bool) = 2 * Fintype.card V
  simple : ∀ x, ¬graph univ l x x
  undirected : ∀ x y, graph univ l x y ↔ graph univ l y x
  sides : ∀ x y, graph univ l x y → x.2 ≠ y.2
  hard : ∃ (d : V × Bool → V × Bool → R) (T : V × Bool → V × Bool → List (V × Bool)),
    (∀ x y, graph univ l x y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x y, uniqueSimple (graph univ l) d x y (T x y)) ∧
    lowerWitness univ univ (vertexSet T) n B ∧
    lowerWitness univ (splitEdges univ univ l) (edgeSet T) n B

theorem bipartite_transfer {G : Finset (V × V)} {w : V → V → R}
    (pos : ∀ x y, baseAdj G l x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (varies : ∃ u v, l u ≠ l v) (p : I → List V)
    (designated : ∀ i ∈ P, along G l (p i) ∧
      ∃ s t, uniqueSimple (baseAdj G l) w s t (p i))
    (hard : lowerWitness P univ (fun i => (p i).toFinset) n B) :
    BipartiteResult V R l n B := by
  obtain ⟨f,pf,sf,hf⟩ := full_levels pos sym
  obtain ⟨d,T,pd,sd,ht,keep⟩ := all_split
    (fun x y _ => pf x y) sf (levels_connected varies)
  have lift_rows : ∀ i ∈ P, ∃ s t, T (s,false) (t,true) = lift (p i) := by
    intro i hi
    obtain ⟨inc,s,t,h⟩ := designated i hi
    have inc' : along univ l (p i) :=
      List.IsChain.imp (fun {x y} h => ⟨mem_univ _,h.2⟩) inc
    exact ⟨s,t,keep s t _ inc' (hf s t _ h)⟩
  exact ⟨by rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm],
    fun x h => bipartite _ x x h rfl, symm _, bipartite _,
    d,T,pd,sd,ht,two_restrictions p hard T lift_rows l⟩

/-- Finite graph-level lower bound from the named external inputs. No
connectedness or uniqueness outside the designated rows is assumed. -/
theorem layered_bipartite (ext : LarsenTrace.{u,v})
    {G : Finset (V × V)} {w : V → V → R}
    (pos : ∀ x y, baseAdj G l x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (p : I → List V)
    (designated : ∀ i ∈ P, along G l (p i) ∧
      ∃ s t, uniqueSimple (baseAdj G l) w s t (p i))
    {L D : ℕ} (h : LayeredInput P univ (fun i => (p i).toFinset) l L D)
    (k C B : ℕ) (size : L ≤ 2^k) (many : Fintype.card V * (k+1) ≤ P.card)
    (degree : Fintype.card V * D ≤ C * (P.card * L))
    (scale : Fintype.card V ≤ (B*L)^2) (pPos : 0 < P.card) (len : 1 < L) :
    BipartiteResult V R l (Fintype.card V) (B^2 * (24*(C+2))^4) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pPos
  have non : 1 < (p i).toFinset.card := (h.length i hi).symm ▸ len
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp non
  have diff : l x ≠ l y := fun e => ne (h.inj i hi x hx y hy e)
  have lb := layered_five_one ext h k C B size (by simpa using many)
    (by simpa using degree) (by simpa using scale) pPos (by omega)
  rw [card_univ] at lb
  exact bipartite_transfer pos sym ⟨x,y,diff⟩ p designated lb

end PathDiscrepancy.Ordered
