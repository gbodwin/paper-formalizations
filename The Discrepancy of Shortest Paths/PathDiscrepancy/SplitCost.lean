import PathDiscrepancy.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordered lower witnesses, §§3,7,9,D. The split edge price is symmetric
whenever the original price is symmetric. A competitor may visit the two copies
of a vertex at separate times. Its projection is allowed to repeat vertices. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V R : Type*} [CommRing R]

def cost (w : V → V → R) : List V → R
  | x::y::t => w x y + cost w (y::t)
  | _ => 0

def route (a : V → V → Prop) (s t : V) (p : List V) :=
  p.head? = some s ∧ p.getLast? = some t ∧ p.IsChain a

def uniqueSimple [LinearOrder R] (a : V → V → Prop) (w : V → V → R)
    (s t : V) (p : List V) :=
  route a s t p ∧ p.Nodup ∧ ∀ q, route a s t q → q.Nodup → q ≠ p → cost w p < cost w q

theorem lift_last (p : List V) :
    (lift p).getLast? = p.getLast?.map (fun v => (v,true)) := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      rw [List.getLast?_cons_cons, ← ih]
      change ((x,false)::(x,true)::(y,false)::(y,true)::lift t).getLast? = _
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      rfl

variable [DecidableEq V] {G : Finset (V × V)} {l : V → ℕ} {S : Finset V}
def price (w : V → V → R) (z : V → R) (x y : V × Bool) :=
  if x.1 = y.1 then z x.1 else w x.1 y.1

omit [CommRing R] in
theorem price_symm (w : V → V → R) (z : V → R) (h : ∀ x y, w x y = w y x)
    (x y : V × Bool) : price w z x y = price w z y x := by
  by_cases he : x.1 = y.1
  · simp [price,he]
  · simp [price,he,Ne.symm he,h x.1 y.1]

theorem lift_cost (w : V → V → R) (z : V → R) (p : List V) (nd : p.Nodup) :
    cost (price w z) (lift p) = cost w p + (p.map z).sum := by
  induction p with
  | nil => simp [lift,cost]
  | cons x t ih =>
    cases t with
    | nil => simp [lift,cost,price]
    | cons y t =>
      have ne : x ≠ y := by
        intro h
        exact (List.nodup_cons.mp nd).1 (by simp [h])
      change price w z (x,false) (x,true) + (price w z (x,true) (y,false) +
        cost (price w z) (lift (y::t))) = _
      rw [ih nd.tail, show cost w (x::y::t) = w x y + cost w (y::t) from rfl]
      simp only [price, ne, ite_true,ite_false,List.map_cons,List.sum_cons]
      ring

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem project_cost (w : V → V → R) {z : V → R} (hz : ∀ x, 0 ≤ z x)
    (q : List (V × Bool)) : cost w (project q) ≤ cost (price w z) q := by
  induction q using List.twoStepInduction with
  | nil => exact le_rfl
  | singleton => exact le_rfl
  | cons_cons x y t _ ih =>
    rw [cost,project,price]
    split
    · exact (ih y).trans (le_add_of_nonneg_left (hz _))
    · obtain ⟨b,e⟩ := project_cons y t
      have h := ih y
      rw [e] at h ⊢
      rw [cost]
      exact add_le_add_right h _

theorem project_route {s t : V} {q : List (V × Bool)}
    (h : route (adj (splitEdges S G l)) (s,false) (t,true) q) :
    route (baseAdj G l) s t (project q) := by
  refine ⟨?_,by rw [project_last,h.2.1]; rfl,project_chain h.2.2⟩
  cases q with
  | nil => exact (by simp [route] at h)
  | cons x a =>
    obtain ⟨b,e⟩ := project_cons x a
    rw [e]
    have hx : x = (s,false) := Option.some.inj h.1
    rw [hx]
    rfl

theorem split_unique [Fintype V] {w : V → V → R} {z : V → R} {s t : V} {p : List V}
    (hz : ∀ x, 0 ≤ z x) (hs : p.head? = some s) (ht : p.getLast? = some t)
    (inside : p.toFinset ⊆ S) (nd : p.Nodup) (inc : along G l p)
    (gap : ∀ q, route (baseAdj G l) s t q → q.length ≤ Fintype.card (V × Bool) → q ≠ p →
      cost w p + (p.map z).sum < cost w q) :
    uniqueSimple (adj (splitEdges S G l)) (price w z) (s,false) (t,true) (lift p) := by
  refine ⟨⟨?_,by rw [lift_last,ht]; rfl,lifted_walk _ _ _ _ inside inc⟩,lift_nodup nd,?_⟩
  · cases p with
    | nil => simp at hs
    | cons x a =>
      have hx : x = s := Option.some.inj hs
      subst x
      rfl
  intro q hq nq ne
  have diff : project q ≠ p := by
    intro e
    apply ne
    rw [← e] at inc ⊢
    cases q with
    | nil => simp [route] at hq
    | cons x a =>
      have hx : x = (s,false) := Option.some.inj hq.1
      subst x
      exact forced hq.2.2 hq.2.1 nq inc
  rw [lift_cost _ _ _ nd]
  have len := Finset.card_le_univ q.toFinset
  rw [List.toFinset_card_of_nodup nq] at len
  exact (gap _ (project_route hq) ((project_length q).trans len) diff).trans_le (project_cost w hz q)

end PathDiscrepancy.Ordered
