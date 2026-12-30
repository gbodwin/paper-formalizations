import Hierarchy.Basic

/-! Outer trajectories and reversed inner copies. The score compares each
outer vertex with the queried trajectory. Along outer edges it cannot
increase. Equality forces the prescribed label and preserves coincidence. -/
set_option autoImplicit false
namespace Hierarchy
variable {V P Q S X : Type} {d t r : ℕ}

def side (i : ℕ) : Bool := decide (i % 2 = 1)

theorem side_next (i : ℕ) : side (i+1) = !side i := by
  unfold side
  by_cases h : i % 2 = 1
  · have g : (i+1) % 2 ≠ 1 := by omega
    simp [h,g]
  · have g : (i+1) % 2 = 1 := by omega
    simp [h,g]

structure Frame (P S X : Type) (r : ℕ) where
  next : ℕ → X → P → X
  valid : ℕ → X → P → Prop
  pos : S → (Bool → P) → ℕ → X
  score : S → (Bool → P) → ℕ → X → ℤ
  start : ∀ f i, i ≤ r → Function.Injective (fun s => pos s f i)
  follows : ∀ s f i, i < r → valid i (pos s f i) (f (side i)) ∧
    next i (pos s f i) (f (side i)) = pos s f (i+1)
  zero : ∀ s f i, i ≤ r → score s f i (pos s f i) = 0
  compare : ∀ s f i x a, i < r → valid i x a →
    score s f (i+1) (next i x a) < score s f i x ∨
    (score s f (i+1) (next i x a) = score s f i x ∧ a = f (side i) ∧
     (next i x a = pos s f (i+1) ↔ x = pos s f i))

namespace Block
variable (B : Block P Q V d t)

def reverse : Block P Q V d t where
  port b := B.port (!b)
  ask q b := B.ask q (!b)
  edge x y := B.edge y x
  mark q x y := B.mark q y x
  level x := d - B.level x
  bonus q x := t - B.bonus q x
  bounded _ := Nat.sub_le _ _
  ends b a := by cases b <;> simp [B.ends]
  rises x y e := by have := B.bounded x; have := B.rises _ _ e; omega
  exclusive _ _ _ _ e f := B.exclusive _ _ _ _ e f
  route q := (B.route q).rev
  cap _ _ := Nat.sub_le _ _
  atEnds q b := by cases b <;> simp [B.atEnds]
  drop q _ _ e g := by have := B.drop q _ _ e g; omega

def orient (i : ℕ) : Block P Q V d t := if side i then B else B.reverse

theorem exit (i : ℕ) (q : Q) : (B.orient i).ask q true = B.ask q (side i) := by
  unfold orient
  cases side i <;> rfl

theorem enter (i : ℕ) (q : Q) : (B.orient (i+1)).ask q false = B.ask q (side i) := by
  unfold orient
  rw [side_next]
  cases side i <;> rfl
end Block

/-- A chain of T unit edges. Interpolation of endpoint bonuses schedules
one unit of decrease per edge until reaching the right bonus. -/
def ramp (a b j : ℕ) := max b (a - j)

theorem ramp_step (a b j : ℕ) :
    ramp a b (j+1) ≤ ramp a b j ∧ ramp a b j ≤ ramp a b (j+1) + 1 := by
  unfold ramp; omega

theorem walk_line {R : V → V → Prop} (f : ℕ → V) {n : ℕ}
    (h : ∀ i, i < n → R (f i) (f (i+1))) : Walk R (f 0) (f n) n := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .join (ih fun i hi => h i (by omega)) (.step (h n (by omega)))

end Hierarchy
