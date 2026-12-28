import Std

/-!
# Walks, paths and undirected edge failures

An ordered traversal is a pair of vertices. Deletion removes *both* traversals
of the given edge. Walks carry their endpoints explicitly, including when
their arc list is empty. The vertex type need not have decidable equality.
-/

namespace RestorableShortestPaths

universe u

abbrev Arc (V : Type u) := V × V
abbrev Route (V : Type u) := List (Arc V)

structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ {x}, ¬ adj x x

variable {V : Type u} {G : Graph V} {s t u v x y : V} {p q r : Route V} {e : Arc V}

/-- The same undirected edge, in either orientation. -/
def SameEdge (e a : Arc V) : Prop := a = e ∨ a = e.swap

theorem sameEdge_swap (e a : Arc V) : SameEdge e a.swap ↔ SameEdge e a := by
  constructor <;> rintro (h | h)
  · exact Or.inr (by rw [← h, Prod.swap_swap])
  · exact Or.inl (by simpa using congrArg Prod.swap h)
  · exact Or.inr (congrArg Prod.swap h)
  · exact Or.inl (by rw [h, Prod.swap_swap])

def Graph.delete (G : Graph V) (e : Arc V) : Graph V where
  adj x y := G.adj x y ∧ ¬ SameEdge e (x, y)
  symm := fun {x y} h =>
    ⟨G.symm h.1, fun h' => h.2 ((sameEdge_swap e (x, y)).mp h')⟩
  loopless := fun h => G.loopless h.1

/-- Lists present sets of failures. Order, orientation and repetitions have no effect. -/
def Graph.without (G : Graph V) : Route V → Graph V
  | [] => G
  | e :: F => (G.without F).delete e

@[simp] theorem Graph.without_nil : G.without [] = G := rfl

@[simp] theorem Graph.without_cons (F : Route V) :
    G.without (e :: F) = (G.without F).delete e := rfl

theorem Graph.without_adj (F : Route V) :
    (G.without F).adj x y ↔ G.adj x y ∧ ∀ a ∈ F, ¬ SameEdge a (x,y) := by
  induction F with
  | nil => simp
  | cons a F ih =>
    change ((G.without F).adj x y ∧ ¬ SameEdge a (x,y)) ↔ _
    rw [ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

inductive Walk (G : Graph V) : V → V → Route V → Prop
  | nil (s : V) : Walk G s s []
  | cons {s v t : V} {p : Route V} : G.adj s v → Walk G v t p → Walk G s t ((s,v) :: p)

/-- The empty route witnesses reachability precisely on the diagonal. -/
def Reach (G : Graph V) (s t : V) : Prop := ∃ p, Walk G s t p

def vertices (t : V) (p : Route V) : List V := p.map Prod.fst ++ [t]

def Simple (t : V) (p : Route V) : Prop := (vertices t p).Nodup

/-- Minimal among *all* walks; simplicity follows below. -/
structure Shortest (G : Graph V) (s t : V) (p : Route V) : Prop where
  walk : Walk G s t p
  min : ∀ q, Walk G s t q → p.length ≤ q.length

def rev (p : Route V) : Route V := p.reverse.map Prod.swap

@[simp] theorem rev_nil : rev ([] : Route V) = [] := rfl

@[simp] theorem rev_cons : rev (e :: p) = rev p ++ [e.swap] := by
  simp [rev]

@[simp] theorem rev_append : rev (p ++ q) = rev q ++ rev p := by
  simp [rev]

@[simp] theorem rev_length : (rev p).length = p.length := by simp [rev]

@[simp] theorem rev_rev : rev (rev p) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

def Avoids (p : Route V) (e : Arc V) : Prop := e ∉ p ∧ e.swap ∉ p

@[simp] theorem avoids_nil : Avoids [] e := by simp [Avoids]

@[simp] theorem avoids_cons {a : Arc V} :
    Avoids (a :: p) e ↔ ¬ SameEdge e a ∧ Avoids p e := by
  unfold Avoids SameEdge
  simp only [List.mem_cons]
  grind

@[simp] theorem avoids_append :
    Avoids (p ++ q) e ↔ Avoids p e ∧ Avoids q e := by
  simp only [Avoids, List.mem_append]
  grind

@[simp] theorem avoids_swap : Avoids p e.swap ↔ Avoids p e := by
  simp [Avoids, and_comm]

@[simp] theorem avoids_rev : Avoids (rev p) e ↔ Avoids p e := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih, sameEdge_swap, and_comm]

theorem not_avoids : ¬ Avoids p e ↔ e ∈ p ∨ e.swap ∈ p := by
  unfold Avoids
  grind

namespace Walk

theorem reach (h : Walk G s t p) : Reach G s t := ⟨p,h⟩

theorem nil_eq (h : Walk G s t []) : s = t := by cases h; rfl

theorem uncons (h : Walk G s t ((u,v) :: q)) :
    s = u ∧ G.adj u v ∧ Walk G v t q := by
  cases h with | cons ha hw => exact ⟨rfl,ha,hw⟩

theorem single (h : G.adj s t) : Walk G s t [(s,t)] := .cons h (.nil t)

theorem append (h : Walk G s u p) (k : Walk G u t q) : Walk G s t (p ++ q) := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha (ih k)

theorem reverse (h : Walk G s t p) : Walk G t s (rev p) := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih =>
    rw [rev_cons]
    exact ih.append (single (G.symm ha))

theorem split (h : Walk G s t (p ++ q)) : ∃ u, Walk G s u p ∧ Walk G u t q := by
  induction p generalizing s with
  | nil => exact ⟨s,.nil s,h⟩
  | cons e p ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨rfl,ha,hw⟩ := h.uncons
    obtain ⟨x,hp,hq⟩ := ih hw
    exact ⟨x,.cons ha hp,hq⟩

theorem cutArc (h : Walk G s t p) (he : (u,v) ∈ p) :
    ∃ a b, p = a ++ (u,v) :: b ∧ Walk G s u a ∧ G.adj u v ∧ Walk G v t b := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp he
  obtain ⟨z,hz,hb⟩ := h.split
  obtain ⟨rfl,ha,hw⟩ := hb.uncons
  exact ⟨a,b,rfl,hz,ha,hw⟩

theorem mem_adj (h : Walk G s t p) (he : e ∈ p) : G.adj e.1 e.2 := by
  obtain ⟨a,b,_,_,ha,_⟩ := h.cutArc he
  exact ha

theorem start_mem (h : Walk G s t p) : s ∈ vertices t p := by
  cases h <;> simp [vertices]

theorem cutVertex (h : Walk G s t p) (hu : u ∈ vertices t p) :
    ∃ a b, p = a ++ b ∧ Walk G s u a ∧ Walk G u t b := by
  rcases List.mem_append.mp hu with h' | h'
  · obtain ⟨⟨z,v⟩,hz,rfl⟩ := List.mem_map.mp h'
    obtain ⟨a,b,rfl,ha,hadj,hb⟩ := h.cutArc hz
    exact ⟨a,(z,v) :: b,rfl,ha,.cons hadj hb⟩
  · obtain rfl := List.mem_singleton.mp h'
    exact ⟨p,[],(List.append_nil p).symm,h,.nil _⟩

theorem delete (h : Walk G s t p) (ha : Avoids p e) : Walk (G.delete e) s t p := by
  induction h with
  | nil => exact .nil _
  | cons hadj _ ih => exact .cons ⟨hadj,(avoids_cons.mp ha).1⟩ (ih (avoids_cons.mp ha).2)

theorem of_delete (h : Walk (G.delete e) s t p) : Walk G s t p ∧ Avoids p e := by
  induction h with
  | nil => exact ⟨.nil _,avoids_nil⟩
  | cons hadj _ ih => exact ⟨.cons hadj.1 ih.1,avoids_cons.mpr ⟨hadj.2,ih.2⟩⟩

/-- Crossing a cut needs no arbitrary indexing into a walk. -/
theorem crossing (h : Walk G s t p) (P : V → Prop) (hs : P s) (ht : ¬ P t) :
    ∃ x y a b, p = a ++ (x,y) :: b ∧ Walk G s x a ∧ G.adj x y ∧
      Walk G y t b ∧ P x ∧ ¬ P y := by
  induction h with
  | nil => exact False.elim (ht hs)
  | @cons s v t p hadj hw ih =>
    by_cases hv : P v
    · obtain ⟨x,y,a,b,rfl,ha,hxy,hb,hx,hy⟩ := ih hv ht
      exact ⟨x,y,(s,v)::a,b,rfl,.cons hadj ha,hxy,hb,hx,hy⟩
    · exact ⟨s,v,[],p,rfl,.nil _,hadj,hw,hs,hv⟩

end Walk

namespace Shortest

theorem nil (s : V) : Shortest G s s [] :=
  ⟨.nil _,fun _ _ => Nat.zero_le _⟩

theorem eq_nil (h : Shortest G s s p) : p = [] :=
  List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h.min [] (.nil s)))

theorem reverse (h : Shortest G s t p) : Shortest G t s (rev p) := by
  refine ⟨h.walk.reverse, fun q hq => ?_⟩
  simpa using h.min _ hq.reverse

theorem left (h : Shortest G s t (p ++ q)) (hp : Walk G s u p) (hq : Walk G u t q) :
    Shortest G s u p := by
  refine ⟨hp, fun r hr => ?_⟩
  have hh := h.min _ (hr.append hq)
  simp only [List.length_append] at hh
  omega

theorem right (h : Shortest G s t (p ++ q)) (hp : Walk G s u p) (hq : Walk G u t q) :
    Shortest G u t q := by
  refine ⟨hq, fun r hr => ?_⟩
  have hh := h.min _ (hp.append hr)
  simp only [List.length_append] at hh
  omega

theorem simple (h : Shortest G s t p) : Simple t p := by
  induction p generalizing s with
  | nil => simp [Simple, vertices]
  | cons e p ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨rfl,ha,hw⟩ := h.walk.uncons
    refine List.nodup_cons.mpr ⟨?_,ih (h.right (Walk.single ha) hw)⟩
    intro hs
    obtain ⟨a,b,rfl,_,hb⟩ := hw.cutVertex hs
    have hh := h.min _ hb
    simp only [List.length_cons, List.length_append] at hh
    omega

theorem delete (h : Shortest G s t p) (ha : Avoids p e) :
    Shortest (G.delete e) s t p :=
  ⟨h.walk.delete ha,fun _ hq => h.min _ hq.of_delete.1⟩

end Shortest

end RestorableShortestPaths
