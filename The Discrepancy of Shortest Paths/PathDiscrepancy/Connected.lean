import PathDiscrepancy.Refine
/-! Connectivity and all-pairs shortest paths in the ordered split. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V : Type*}

def Reach (a : V → V → Prop) (x y : V) := ∃ p, route a x y p

theorem Reach.refl (a : V → V → Prop) (x : V) : Reach a x x :=
  ⟨[x], rfl, rfl, .singleton _⟩

theorem Reach.pre {a : V → V → Prop} {x y z : V}
    (h : Reach a y z) (e : a x y) : Reach a x z := by
  obtain ⟨p,hp⟩ := h
  cases p with
  | nil => simp [route] at hp
  | cons u b =>
    have same : u = y := Option.some.inj hp.1
    subst u
    exact ⟨x::y::b,rfl,by rw [List.getLast?_cons_cons]; exact hp.2.1,
      List.isChain_cons_cons.mpr ⟨e,hp.2.2⟩⟩

variable [DecidableEq V] [Fintype V] {G : Finset (V × V)} {l : V → ℕ}

abbrev graph (G : Finset (V × V)) (l : V → ℕ) := adj (splitEdges univ G l)

theorem internal_adj (G : Finset (V × V)) (l : V → ℕ) (x : V) :
    graph G l (x,false) (x,true) := by simp [graph,adj,splitEdges]

theorem enter {x : V} {b : Bool} {z : V × Bool} (h : Reach (graph G l) (x,b) z)
    (c : Bool) : Reach (graph G l) (x,c) z := by
  cases b <;> cases c
  · exact h
  · exact h.pre ((symm _ _ _).mp (internal_adj G l x))
  · exact h.pre (internal_adj G l x)
  · exact h

theorem forward {x y : V} (xy : (x,y) ∈ G ∧ l x < l y) :
    graph G l (x,true) (y,false) := by
  exact ⟨rfl,mem_union.mpr (.inr (mem_image.mpr ⟨(x,y),mem_filter.mpr xy,rfl⟩))⟩

theorem climb {x y : V} (r : Reach (baseAdj G l) x y) (b c : Bool) :
    Reach (graph G l) (x,b) (y,c) := by
  obtain ⟨p,h⟩ := r
  induction p using List.twoStepInduction generalizing x b with
  | nil => simp [route] at h
  | singleton u =>
    have e : u = x := Option.some.inj h.1
    have f : u = y := Option.some.inj h.2.1
    subst x y
    exact enter (Reach.refl _ (u,c)) b
  | cons_cons u v t _ ih =>
    have e : u = x := Option.some.inj h.1
    subst x
    obtain ⟨uv,rest⟩ := List.isChain_cons_cons.mp h.2.2
    have tail : route (baseAdj G l) v y (v::t) := ⟨rfl,by simpa using h.2.1,rest⟩
    rcases uv with uv|vu
    · exact enter ((ih v false tail).pre (forward uv)) b
    · exact enter ((ih v true tail).pre ((symm _ _ _).mp (forward vu))) b

theorem connected_split (h : ∀ x y, Reach (baseAdj G l) x y) :
    ∀ u v, Reach (graph G l) u v :=
  fun ⟨x,b⟩ ⟨y,c⟩ => climb (h x y) b c

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem positive_price {w : V → V → R} (pos : ∀ u v, baseAdj G l u v → 0 < w u v)
    (u v : V × Bool) (h : graph G l u v) :
    0 < price w (fun _ => 1) u v := by
  unfold price
  split
  · exact zero_lt_one
  · next ne =>
    apply pos
    unfold graph adj at h
    split at h
    · exact .inl (connector (Ne.symm ne) h.2)
    · exact .inr (connector ne h.2)

/-- Every designated increasing shortest path survives in a single all-pairs
table on the same doubled bipartite graph with positive symmetric weights. -/
theorem all_split {w : V → V → R} (pos : ∀ u v, baseAdj G l u v → 0 < w u v)
    (sym : ∀ u v, w u v = w v u) (conn : ∀ x y, Reach (baseAdj G l) x y) :
    ∃ (d : V × Bool → V × Bool → R) (T : V × Bool → V × Bool → List (V × Bool)),
      (∀ u v, graph G l u v → 0 < d u v) ∧ (∀ u v, d u v = d v u) ∧
      (∀ u v, uniqueSimple (graph G l) d u v (T u v)) ∧
      (∀ s t p, along G l p → uniqueSimple (baseAdj G l) w s t p →
        T (s,false) (t,true) = lift p) := by
  obtain ⟨c,hc,hs⟩ := ordered_split G l w pos
  let f := fun x y => c * w x y
  have pf : ∀ x y, baseAdj G l x y → 0 < f x y :=
    fun x y xy => mul_pos hc (pos x y xy)
  have sf : ∀ x y, f x y = f y x := fun x y => congrArg (c * ·) (sym x y)
  obtain ⟨d,hd,T,ht,keep⟩ := tie_break (positive_price pf)
    (price_symm f _ sf) (connected_split conn)
  exact ⟨d,T,hd.pos,hd.sym,ht,fun s t p inc h =>
    keep _ _ _ (hs univ (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
      s t p (subset_univ _) inc h)⟩

end PathDiscrepancy.Ordered
