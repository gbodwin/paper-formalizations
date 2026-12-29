import PathDiscrepancy.BoxMetric
import PathDiscrepancy.Keys

/-! The same edge coloring works for every geodesic in a rectangle.
Compute the two alternating sums separately by telescoping. -/
namespace PathDiscrepancy.Box
open Ordered Drawing
variable {m s t y : Point} {p : List Point}

def bit (i j : ℕ) : Bool := decide (min i j % 2 = 0)
def parity (u v : Point) := if u.1 = v.1 then bit u.2 v.2 else bit u.1 v.1
def color : Sym2 Point → Bool := Sym2.lift ⟨parity,by
  intro a b
  simp only [parity,bit,eq_comm (a := a.1) (b := b.1),min_comm a.1 b.1,min_comm a.2 b.2]⟩

def balance (i j : ℕ) : ℤ :=
  if i ≤ j then ((j%2:ℕ):ℤ) - ((i%2:ℕ):ℤ) else ((i%2:ℕ):ℤ) - ((j%2:ℕ):ℤ)
def delta (u v : Point) := balance u.1 v.1 + balance u.2 v.2

theorem one_axis {i j z : ℕ} (e : near i j) (d : gap i z = gap j z + 1) :
    balance i z = sign (bit i j) + balance j z := by
  unfold gap at d
  unfold near at e
  unfold balance sign bit
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem telescope (h : adj m s y) (d : dist s t = dist y t + 1) :
    delta s t = sign (color s(s,y)) + delta y t := by
  change delta s t = sign (parity s y) + delta y t
  unfold delta parity
  unfold dist at d
  rcases h.2.2 with ⟨a,b⟩|⟨a,b⟩
  · have ne : s.1 ≠ y.1 := by unfold near at a; omega
    rw [ite_eq_right ne,b,one_axis a (show gap s.1 t.1 = gap y.1 t.1 + 1 by rw [b] at d; omega)]
    ring
  rw [ite_eq_left a,a,one_axis b (show gap s.2 t.2 = gap y.2 t.2 + 1 by rw [a] at d; omega)]
  ring

theorem sum_eq (h : route (adj m) s t p) (d : steps p = dist s t) :
    cost (fun x y => sign (color s(x,y))) p = delta s t := by
  induction p using List.twoStepInduction generalizing s with
  | nil => simp [route] at h
  | singleton u =>
    have e : u = s := Option.some.inj h.1
    have f : u = t := Option.some.inj h.2.1
    subst s t
    simp [cost,delta,balance]
  | cons_cons u v p _ ih =>
    have e : u = s := Option.some.inj h.1
    subst s
    have a := tail_route h
    have b := lower a
    have c := (List.isChain_cons_cons.mp h.2.2).1
    have l := lipschitz c t
    have z : steps (u::v::p) = steps (v::p)+1 := by simp [steps]
    rw [cost,ih v a (by omega),telescope c (t := t) (by omega)]

theorem grid_bound (a : inside m s) (b : inside m t)
    (h : route (adj m) s t p) (best : ∀ q, route (adj m) s t q → steps p ≤ steps q) :
    |cost (fun x y => sign (color s(x,y))) p| ≤ 2 := by
  obtain ⟨q,hq,d⟩ := achieve a b
  have eq := le_antisymm ((best q hq).trans_eq d) (lower h)
  rw [sum_eq h eq,abs_le]
  unfold delta balance
  split_ifs <;> omega

end PathDiscrepancy.Box
