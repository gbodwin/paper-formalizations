import PathDiscrepancy.Shatter
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Fintype.Prod
/-! Directed, weighted walks for §3 and §4 of 2401.15781v4. A walk is its arc list.
Weights are in an ordered additive group, in particular they may be real. -/
namespace PathDiscrepancy
namespace Directed

variable {V R : Type*}
abbrev Arc (V : Type*) := V × V

def vertices (p : List (Arc V)) (t : V) := p.map Prod.fst ++ [t]

inductive Walk (E : Finset (Arc V)) : V → List (Arc V) → V → Prop
  | nil (u) : Walk E u [] u
  | cons {u v t p} : (u,v) ∈ E → Walk E v p t → Walk E u ((u,v)::p) t

variable {E : Finset (Arc V)} {s t u v : V} {p q r : List (Arc V)}

theorem Walk.append (hp : Walk E s p u) (hq : Walk E u q t) : Walk E s (p ++ q) t := by
  induction hp with
  | nil => exact hq
  | cons he _ ih => exact .cons he (ih hq)

theorem Walk.cut (h : Walk E s (p ++ q) t) :
    ∃ u, Walk E s p u ∧ Walk E u q t := by
  induction p generalizing s with
  | nil => exact ⟨s, .nil _, h⟩
  | cons e p ih =>
    cases h with
    | cons he ht =>
      obtain ⟨w, hp, hq⟩ := ih ht
      exact ⟨w, .cons he hp, hq⟩

theorem Walk.head (h : Walk E s p t) : ∃ a, vertices p t = s :: a := by
  cases h with
  | nil => exact ⟨[], rfl⟩
  | @cons _ _ _ p _ _ => exact ⟨vertices p t, rfl⟩

theorem Walk.cutVertex (h : Walk E s p t) (a b : List V)
    (he : vertices p t = a ++ u :: b) :
    ∃ l r, p = l ++ r ∧ Walk E s l u ∧ Walk E u r t ∧
      l.map Prod.fst = a ∧ vertices r t = u :: b := by
  induction a generalizing s p with
  | nil =>
    obtain ⟨xs, hxs⟩ := h.head
    have : s = u := (List.cons.inj (hxs.symm.trans he)).1
    subst s
    exact ⟨[], p, rfl, .nil _, h, rfl, he⟩
  | cons x a ih =>
    cases h with
    | nil =>
      have bad := congrArg List.length he
      simp [vertices] at bad
    | @cons i j k es h₁ h₂ =>
      change s :: vertices es t = x :: (a ++ u :: b) at he
      obtain ⟨rfl, ht⟩ := List.cons.inj he
      obtain ⟨l, r, rfl, hl, hr, hm, hv⟩ := ih h₂ ht
      exact ⟨(s,j)::l,r,rfl,.cons h₁ hl,hr,by simp [hm],hv⟩

variable [AddCommGroup R]
variable {w : Arc V → R}

def cost (w : Arc V → R) (p : List (Arc V)) := (p.map w).sum

@[simp] theorem cost_append (w : Arc V → R) (p q : List (Arc V)) :
    cost w (p ++ q) = cost w p + cost w q := by simp [cost]

variable [LinearOrder R]

/-- Minimum cost against all walks, simple representative, and uniqueness only among
simple minimizers. In particular this does not rule out zero-cost cycles. -/
structure UniqueShortest (E : Finset (Arc V)) (w : Arc V → R)
    (s : V) (p : List (Arc V)) (t : V) : Prop where
  walk : Walk E s p t
  simple : (vertices p t).Nodup
  least : ∀ q, Walk E s q t → cost w p ≤ cost w q
  unique : ∀ q, Walk E s q t → (vertices q t).Nodup → cost w q = cost w p → q = p

theorem UniqueShortest.arcs (h : UniqueShortest E w s p t) : p.Nodup :=
  (List.nodup_append'.mp h.simple).1.of_map _

theorem UniqueShortest.loop (h : UniqueShortest E w s p s) : p = [] := by
  have simple := h.simple
  cases h.walk with
  | nil => rfl
  | cons _ _ => simp [vertices] at simple

variable [IsOrderedAddMonoid R]

/-- Optimal substructure with no strict positivity assumption. -/
theorem UniqueShortest.segment (h : UniqueShortest E w s (p ++ q ++ r) t)
    (hp : Walk E s p u) (hq : Walk E u q v) (hr : Walk E v r t)
    {other : List (Arc V)} (hu : UniqueShortest E w u other v) : q = other := by
  have le := h.least (p ++ other ++ r) ((hp.append hu.walk).append hr)
  simp only [cost_append, add_le_add_iff_right, add_le_add_iff_left] at le
  apply hu.unique _ hq _ (le_antisymm le (hu.least _ hq))
  obtain ⟨b, hb⟩ := hr.head
  have hs := h.simple
  change ((p ++ q ++ r).map Prod.fst ++ [t]).Nodup at hs
  rw [List.map_append, List.map_append, List.append_assoc, List.append_assoc] at hs
  change (p.map Prod.fst ++ (q.map Prod.fst ++ vertices r t)).Nodup at hs
  rw [hb] at hs
  have hh := (List.nodup_append'.mp hs).2.1
  change (q.map Prod.fst ++ [v]).Nodup
  have : ((q.map Prod.fst ++ [v]) ++ b).Nodup := by simpa using hh
  exact (List.nodup_append'.mp this).1

variable [Fintype V] [DecidableEq V]
variable {π : V → V → List (Arc V)}

def vertexRows (π : V → V → List (Arc V)) : Finset (List V) :=
  (Finset.univ : Finset (V × V)).image (fun xy => vertices (π xy.1 xy.2) xy.2)

def edgeRows (π : V → V → List (Arc V)) : Finset (List (Arc V)) :=
  (Finset.univ : Finset (V × V)).image (fun xy => π xy.1 xy.2)

/-- The vertex formulation of directed consistency, including self pairs. -/
theorem vertex_consistent (all : ∀ x y, UniqueShortest E w x (π x y) y) :
    consistent (vertexRows π) (fun x y => vertices (π x y) y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨⟨x,y⟩, _, rfl⟩ := Finset.mem_image.mp hl
    exact (all x y).simple
  · intro x
    change vertices (π x x) x = [x]
    rw [(all x x).loop]
    rfl
  · intro a b z i j hrow
    obtain ⟨⟨x,y⟩, _, he⟩ := Finset.mem_image.mp hrow
    have h := all x y
    obtain ⟨l,mid,hl,wl,wm,_,hm⟩ := h.walk.cutVertex a (z ++ j :: b) he
    obtain ⟨q,r,hq,wq,wr,hs,_⟩ := wm.cutVertex (i :: z) b (u := j) hm
    rw [hl, hq, ← List.append_assoc] at h
    change vertices (π i j) j = _
    rw [← h.segment wl wq wr (all i j), vertices, hs]
    rfl

/-- In the line graph a segment begins with the first arc, follows the unique
path from its head to the final arc's tail, then follows the final arc. -/
def arcSegment (π : V → V → List (Arc V)) (e f : Arc V) : List (Arc V) :=
  if e = f then [e] else e :: (π e.2 f.1 ++ [f])

theorem edge_consistent (all : ∀ x y, UniqueShortest E w x (π x y) y) :
    consistent (edgeRows π) (arcSegment π) := by
  refine ⟨?_, fun e => by simp [arcSegment], ?_⟩
  · intro l hl
    obtain ⟨⟨x,y⟩, _, rfl⟩ := Finset.mem_image.mp hl
    exact (all x y).arcs
  · intro a b z e f hrow
    obtain ⟨⟨x,y⟩, _, he⟩ := Finset.mem_image.mp hrow
    change π x y = _ at he
    have h := all x y
    rw [he] at h
    have ne : e ≠ f := by
      intro eq
      have hn := (List.nodup_append'.mp h.arcs).2.1
      exact (List.nodup_cons.mp hn).1 (by simp [eq])
    simp only [arcSegment, ne, ↓reduceIte]
    obtain ⟨u, wa, wm⟩ := h.walk.cut
    cases wm with
    | @cons _ i _ _ ei rest =>
      obtain ⟨v, wz, wf⟩ := rest.cut
      have we := wa.append (Walk.cons ei (.nil _))
      have heq := h
      rw [show a ++ (u,i) :: (z ++ f :: b) =
          (a ++ [(u,i)]) ++ z ++ f :: b by simp] at heq
      cases wf with
      | cons _ _ =>
        rw [← heq.segment we wz (Walk.cons ‹_› ‹_›) (all i v)]

end Directed
end PathDiscrepancy
