import PathDiscrepancy.ErdosGrid
import Mathlib.Data.Nat.GCD.Basic

/-! Integer coordinates. A reflected y-coordinate accommodates negative
slopes. The signed intercept is multiplied by the positive x step. -/
namespace PathDiscrepancy.Square
open Finset

abbrev Site := ℕ × ℕ
abbrev Tag := Site × Bool × ℤ
def sites (N : ℕ) := range N ×ˢ range N

def flip (N : ℕ) (s : Bool) (y : ℕ) := if s then N-1-y else y

def mark (N : ℕ) (d : Site) (s : Bool) (p : Site) : ℤ :=
  (d.1:ℤ)*flip N s p.2 - (d.2:ℤ)*p.1

def row (N : ℕ) (l : Tag) := (sites N).filter fun p => mark N l.1 l.2.1 p = l.2.2

variable {N : ℕ} {l : Tag} {p q : Site}

theorem coords : p ∈ sites N ↔ p.1 < N ∧ p.2 < N := by simp [sites]

theorem flip_ok (s : Bool) {y : ℕ} (hy : y < N) :
    flip N s y < N ∧ flip N s (flip N s y) = y := by
  cases s <;> simp [flip] <;> omega

theorem in_row : p ∈ row N l ↔ p ∈ sites N ∧ mark N l.1 l.2.1 p = l.2.2 :=
  mem_filter

theorem move {a b x x' y y' : ℕ} (pos : 0 < a) (cop : a.Coprime b)
    (eq : (a:ℤ)*y-b*x = (a:ℤ)*y'-b*x') (le : x ≤ x') :
    ∃ j : ℕ, x' = x + a*j ∧ y' = y + b*j := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  push_cast at eq
  have e : (a:ℤ)*y' = a*y+b*t := by linarith
  have h : a*y' = a*y+b*t := by exact_mod_cast e
  have dvd : a ∣ b*t := (Nat.dvd_add_right (dvd_mul_right a y)).mp (h ▸ dvd_mul_right a y')
  obtain ⟨j,rfl⟩ := cop.dvd_of_dvd_mul_left dvd
  exact ⟨j,rfl,Nat.eq_of_mul_eq_mul_left pos (h.trans (by ring))⟩

def atStep (N : ℕ) (l : Tag) (p : Site) (j : ℕ) : Site :=
  (p.1+l.1.1*j, flip N l.2.1 (flip N l.2.1 p.2+l.1.2*j))

theorem progress (a : 0 < l.1.1) (cop : Nat.Coprime l.1.1 l.1.2)
    (hp : p ∈ row N l) (hq : q ∈ row N l) (le : p.1 ≤ q.1) :
    ∃ j : ℕ, q.1 = p.1 + l.1.1*j ∧
      flip N l.2.1 q.2 = flip N l.2.1 p.2 + l.1.2*j := by
  exact move a cop ((in_row.mp hp).2.trans (in_row.mp hq).2.symm) le

theorem fill (hp : p ∈ row N l) (j : ℕ)
    (x : p.1 + l.1.1*j < N) (y : flip N l.2.1 p.2 + l.1.2*j < N) :
    atStep N l p j ∈ row N l := by
  refine in_row.mpr ⟨coords.mpr ⟨x,(flip_ok l.2.1 y).1⟩,?_⟩
  rw [← (in_row.mp hp).2]
  simp only [mark,atStep,(flip_ok l.2.1 y).2]
  push_cast
  ring

end PathDiscrepancy.Square
