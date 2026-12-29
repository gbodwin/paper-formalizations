import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import LightEFTSpanners.CorrectedResidualCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Integral residual flow on materialized square tables. Each
successful search adds one unit, with cancellation on reversed arcs. -/
namespace LightEFTSpanners.Flow
open Finset
variable {n : ℕ}

abbrev Square (n : ℕ) (α : Type) := Vector (Vector α n) n
abbrev Capacity (n : ℕ) := Square n ℕ
abbrev Flux (n : ℕ) := Square n ℤ

def atCell {α : Type} (a : Square n α) (u v : V n) := a[u.val][v.val]
def tabulate {α : Type} (f : V n → V n → α) : Square n α :=
  Vector.ofFn fun u => Vector.ofFn (f u)

@[simp] theorem at_cell {α : Type} (f : V n → V n → α) (u v : V n) :
    atCell (tabulate f) u v = f u v := by simp [atCell,tabulate]

def point (a x : V n) : ℤ := if x = a then 1 else 0

def changeAt (u v : V n) (e : V n × V n) : ℤ :=
  (if e = (u,v) then 1 else 0) - (if e = (v,u) then 1 else 0)

def delta (xs : Arcs n) (u v : V n) := (xs.map (changeAt u v)).sum

def residual (c : Capacity n) (a : Flux n) : Residual n :=
  fun u v => decide (atCell a u v < (↑(atCell c u v) : ℤ))

def push (a : Flux n) (xs : Arcs n) : Flux n :=
  tabulate fun u v => atCell a u v + delta xs u v

def zero (n : ℕ) : Flux n := tabulate fun _ _ => 0

structure Feasible (c : Capacity n) (s t : V n) (r : ℕ) (a : Flux n) : Prop where
  skew : ∀ u v, atCell a u v = -atCell a v u
  cap : ∀ u v, atCell a u v ≤ (↑(atCell c u v) : ℤ)
  balance : ∀ u, ∑ v, atCell a u v = (r:ℤ)*(point s u - point t u)

theorem zero_feasible (c : Capacity n) (s t : V n) : Feasible c s t 0 (zero n) := by
  constructor <;> intros <;> simp [zero]

theorem delta_skew (xs : Arcs n) (u v : V n) : delta xs u v = -delta xs v u := by
  induction xs with
  | nil => simp [delta]
  | cons e xs ih =>
    change changeAt u v e + delta xs u v = -(changeAt v u e + delta xs v u)
    unfold changeAt
    omega

theorem delta_nonpos {xs : Arcs n} {u : V n} (hu : u ∉ xs.map Prod.fst) (v : V n) :
    delta xs u v ≤ 0 := by
  induction xs with
  | nil => simp [delta]
  | cons e xs ih =>
    have h : e ≠ (u,v) := by
      rintro rfl
      exact hu (List.mem_cons_self ..)
    have ht := ih (fun he => hu (List.mem_cons_of_mem _ he))
    change changeAt u v e + delta xs u v ≤ 0
    simp only [changeAt,h,ite_false]
    split <;> omega

theorem delta_limit {g : Residual n} {s t : V n} {xs : Arcs n}
    (hr : Route g t s xs) (hd : (xs.map Prod.fst).Nodup) (u v : V n) :
    delta xs u v ≤ 1 ∧ (0 < delta xs u v → g u v = true) := by
  induction hr with
  | stop => simp [delta]
  | @go a b xs he _ ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hd
    obtain ⟨h1,h2⟩ := ih hn
    change changeAt u v (a,b) + delta xs u v ≤ 1 ∧
      (0 < changeAt u v (a,b) + delta xs u v → g u v = true)
    by_cases h : (a,b) = (u,v)
    · cases h
      have hn : delta xs u v ≤ 0 := delta_nonpos ha v
      refine ⟨le_trans (Int.add_le_add_left hn _) ?_,fun _ => he⟩
      unfold changeAt
      split_ifs <;> decide
    · have hle : changeAt u v (a,b) ≤ 0 := by
        simp only [changeAt,h,ite_false]
        split <;> omega
      exact ⟨by omega,fun hx => h2 (by omega)⟩

theorem row_change (a b u : V n) : ∑ v, changeAt u v (a,b) = point a u - point b u := by
  rw [show (fun v => changeAt u v (a,b)) =
      fun v => (if v = b then point a u else 0) - (if v = a then point b u else 0) by
        funext v
        simp only [changeAt,point,Prod.mk.injEq]
        split_ifs <;> grind]
  rw [sum_sub_distrib]
  simp

theorem delta_balance {g : Residual n} {s t : V n} {xs : Arcs n}
    (hr : Route g t s xs) (u : V n) :
    ∑ v, delta xs u v = point s u - point t u := by
  induction hr with
  | stop => simp [delta]
  | @go a b xs he h ih =>
    have hx (v : V n) : delta ((a,b)::xs) u v = changeAt u v (a,b)+delta xs u v := rfl
    simp only [hx,sum_add_distrib,row_change,ih]
    omega

theorem push_feasible {s t : V n} {c : Capacity n} {a : Flux n} {r : ℕ} {xs : Arcs n}
    (ha : Feasible c s t r a) (hr : Route (residual c a) t s xs)
    (hd : (xs.map Prod.fst).Nodup) : Feasible c s t (r+1) (push a xs) := by
  constructor
  · intro u v
    simp only [push,at_cell]
    have := ha.skew u v
    have := delta_skew xs u v
    omega
  · intro u v
    simp only [push,at_cell]
    obtain ⟨h1,h2⟩ := delta_limit hr hd u v
    have := ha.cap u v
    by_cases h : 0 < delta xs u v
    · have hh := of_decide_eq_true (h2 h)
      omega
    · omega
  · intro u
    simp only [push,at_cell,sum_add_distrib,ha.balance,delta_balance hr,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul]

end LightEFTSpanners.Flow
