import PathDiscrepancy.Planar
import PathDiscrepancy.Refine

/-! Claims 6.6 and 6.7 on the expanded graph. Each edge joins two
consecutive vertical layers. The shift is made before suppression. -/
namespace PathDiscrepancy.Drawing
open Ordered
variable {V R : Type*} {a : V → V → Prop} {l : V → ℕ}

def steps (p : List V) := p.length - 1

def consecutive (a : V → V → Prop) (l : V → ℕ) :=
  ∀ x y, a x y → l y = l x + 1 ∨ l x = l y + 1

def up (l : V → ℕ) (p : List V) := p.IsChain (fun x y => l y = l x + 1)

theorem tail_route {x y z : V} {b : List V} (h : route a x z (x::y::b)) :
    route a y z (y::b) := ⟨rfl,by simpa using h.2.1,(List.isChain_cons_cons.mp h.2.2).2⟩

theorem step_count (layers : consecutive a l) {s t : V} {p : List V}
    (h : route a s t p) :
    l t ≤ l s + steps p ∧ (l t = l s + steps p ↔ up l p) := by
  induction p using List.twoStepInduction generalizing s with
  | nil => simp [route] at h
  | singleton x =>
    have e : x = s := Option.some.inj h.1
    have f : x = t := Option.some.inj h.2.1
    subst s t
    simp [steps,up]
  | cons_cons x y b _ ih =>
    have e : x = s := Option.some.inj h.1
    subst s
    have uv := layers _ _ (List.isChain_cons_cons.mp h.2.2).1
    obtain ⟨le,eq⟩ := ih y (tail_route h)
    have char : up l (x::y::b) ↔ l y = l x + 1 ∧ up l (y::b) :=
      List.isChain_cons_cons
    rw [char,← eq]
    simp only [steps,List.length_cons] at *
    omega

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {w : V → V → R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem shifted_cost (w : V → V → R) (W : R) (p : List V) :
    cost (fun x y => w x y + W) p = cost w p + (steps p : R)*W := by
  induction p using List.twoStepInduction with
  | nil => simp [cost,steps]
  | singleton => simp [cost,steps]
  | cons_cons x y b _ ih =>
    have st : steps (x::y::b) = steps (y::b) + 1 := by simp [steps]
    rw [cost,ih y,show cost w (x::y::b) = w x y + cost w (y::b) from rfl,st,
      Nat.cast_add,Nat.cast_one]
    ring

theorem walk_nonneg (nn : ∀ x y, a x y → 0 ≤ w x y) {p : List V}
    (h : p.IsChain a) : 0 ≤ cost w p := by
  induction p using List.twoStepInduction with
  | nil => exact le_rfl
  | singleton => exact le_rfl
  | cons_cons x y b _ ih =>
    obtain ⟨xy,hb⟩ := List.isChain_cons_cons.mp h
    exact add_nonneg (nn _ _ xy) (ih y hb)

theorem shift_unique (layers : consecutive a l) (nn : ∀ x y, a x y → 0 ≤ w x y)
    {s t : V} {p : List V} (h : route a s t p) (nd : p.Nodup) (inc : up l p)
    {W : R} (large : cost w p < W)
    (rising : ∀ q, route a s t q → up l q → q ≠ p → cost w p < cost w q) :
    uniqueSimple a (fun x y => w x y + W) s t p := by
  refine ⟨h,nd,?_⟩
  intro q hq _ ne
  rw [shifted_cost,shifted_cost]
  have hp := (step_count layers h).2.mpr inc
  obtain ⟨le,eq⟩ := step_count layers hq
  by_cases more : steps p < steps q
  · exact extraHop large (walk_nonneg nn hq.2.2) ((walk_nonneg nn h.2.2).trans_lt large) more
  have e : steps q = steps p := by omega
  rw [e]
  exact add_lt_add_left (rising q hq (eq.mp (by omega)) ne) _

end PathDiscrepancy.Drawing
