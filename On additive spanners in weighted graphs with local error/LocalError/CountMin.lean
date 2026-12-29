import LocalError.DemandCharge

namespace LocalError.TwoDP
open Ordered

/-- Logical charges for the two operands of each key comparison. -/
structure Bill where
  tests : ℕ
  terms : ℕ
deriving Repr

def Bill.plus (x y : Bill) : Bill := ⟨x.tests + y.tests,x.terms + y.terms⟩

def Bill.ok (h s : ℕ) (x : Bill) := x.tests ≤ s ∧ x.terms ≤ 2*h*x.tests

theorem Bill.merge {h a b : ℕ} {x y : Bill} (hx : Bill.ok h a x) (hy : Bill.ok h b y) :
    Bill.ok h (a+b) (x.plus y) :=
  ⟨Nat.add_le_add hx.1 hy.1,by simp only [Bill.plus,Nat.mul_add];exact Nat.add_le_add hx.2 hy.2⟩

def total {A : Type} (l : List A) (f : A → Bill) : Bill :=
  ⟨(l.map (fun x => (f x).tests)).sum,(l.map (fun x => (f x).terms)).sum⟩

theorem total_ok {A : Type} {h s : ℕ} {l : List A} {f : A → Bill}
    (hx : ∀ x ∈ l, Bill.ok h s (f x)) : Bill.ok h (l.length*s) (total l f) := by
  induction l with
  | nil => simp [total,Bill.ok]
  | cons x l ih =>
    have hh := Bill.merge (hx x (by simp)) (ih fun y hy => hx y (by simp [hy]))
    simpa [Bill.ok,Bill.plus,total,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh

variable {A B : Type} [LinearOrder B]

def meter (key : A → B) (cost : A → ℕ) : List A → Option A × Bill
  | [] => (none,⟨0,0⟩)
  | x::xs =>
    let a := meter key cost xs
    let q := a.1
    let c := a.2
    match q with
    | none => (some x,c)
    | some y => (if key x ≤ key y then some x else some y,c.plus ⟨1,cost x + cost y⟩)

theorem erase (key : A → B) (cost : A → ℕ) (l : List A) :
    (meter key cost l).1 = chooseMin key l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [meter,chooseMin,← ih]
    cases (meter key cost l).1 <;> rfl

theorem meter_ok {key : A → B} {cost : A → ℕ} {h : ℕ} {l : List A}
    (hc : ∀ x ∈ l, cost x ≤ h) :
    (meter key cost l).2.tests = l.length-1 ∧ Bill.ok h (l.length-1) (meter key cost l).2 := by
  induction l with
  | nil => simp [meter,Bill.ok]
  | cons x l ih =>
    obtain ⟨he,hb⟩ := ih (fun y hy => hc y (by simp [hy]))
    have hx := hc x (by simp)
    rw [meter]
    cases hq : (meter key cost l).1 with
    | none =>
      rw [erase,empty_iff] at hq
      subst l
      simp [meter,Bill.ok]
    | some y =>
      rw [erase] at hq
      obtain ⟨a,b,hl,_⟩ := (first_min _ _ hq).2
      have hy := hc y (by rw [hl];simp)
      have hn : 0 < l.length := by rw [hl]; simp
      have hz : Bill.ok h 1 ⟨1,cost x+cost y⟩ := ⟨le_rfl,by dsimp;omega⟩
      have hm := Bill.merge hb hz
      rw [show l.length-1+1 = (x::l).length-1 by simp;omega] at hm
      exact ⟨by dsimp [Bill.plus]; omega,hm⟩

end LocalError.TwoDP
