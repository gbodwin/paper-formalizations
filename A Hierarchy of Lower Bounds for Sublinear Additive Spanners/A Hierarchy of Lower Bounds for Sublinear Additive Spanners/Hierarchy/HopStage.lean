import Hierarchy.HopScore
import Hierarchy.Stage
set_option autoImplicit false
namespace Hierarchy.Hop.Outer
open Classical
open Product (Stage index index_val localVal live part_le shifted)
noncomputable section
variable {P Q V S X : Type} {d t r c : ℕ}
variable (B : Net P Q V d t r c) (F : Frame P S X (r+1))

def gate (r i : ℕ) (x : X) (b : Bool) (a : P) : Stage X V r :=
  (index r i, x, if live r i then some ((B.orient i).port b a) else none)

def start (d t i : ℕ) := i * t + (i-1)*d
def dist (d t r : ℕ) := (r+1)*t + r*d

def level (u : Stage X V r) := start d t u.1 +
  localVal r u.1 (B.orient u.1).level u.2.2

def trace (q : S × Q) (i : ℕ) := F.pos q.1 (B.ask q.2) i

variable [Inhabited V]
def amount (q : Q) (u : Stage X V r) :=
  (u.1.val-1)*t + localVal r u.1 ((B.orient u.1).bonus q) (some (u.2.2.getD default))

def bonus (q : S × Q) (u : Stage X V r) :=
  if u.2.1 = trace B F q u.1 then amount B q.2 u else if 0 < F.score q.1 (B.ask q.2) u.1 u.2.1 then r*t else 0

theorem amount_le (q : Q) (u : Stage X V r) : amount B q u ≤ r*t :=
  part_le (by omega) (B.orient _ |>.cap _) _

theorem bonus_le (q : S × Q) (u : Stage X V r) : bonus B F q u ≤ r*t :=
  tag_le F q.1 (B.ask q.2) u.1 u.2.1 (amount_le B _ _)

omit [Inhabited V] in
theorem level_le (u : Stage X V r) : level B u ≤ dist d t r := by
  have h : u.1.val ≤ r+1 := by omega
  unfold level start dist
  rw [Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (part_le h (B.orient _).bounded _)

omit [Inhabited V] in
theorem level_gate {i : ℕ} (hi : i ≤ r+1) (x : X) (b : Bool) (a : P) :
    level B (gate B r i x b a) = start d t i + if live r i ∧ b then d else 0 := by
  by_cases k : live r i <;> simp [gate, level, localVal, hi, k, Net.ends]

theorem bonus_gate (q : S × Q) {i : ℕ} (hi : i ≤ r+1) (b : Bool) :
    bonus B F q (gate B r i (trace B F q i) b ((B.orient i).ask q.2 b)) =
      (i-1)*t + if live r i ∧ b then t else 0 := by
  by_cases k : live r i <;> simp [gate, bonus, trace, amount, localVal, hi, k, Net.atEnds]

omit [Inhabited V] in
theorem bridge_rise {i : ℕ} (hi : i < r+1) (x y : X) (a : P) :
    level B (gate B r (i+1) y false a) = level B (gate B r i x true a) + t := by
  rw [level_gate B hi, level_gate B hi.le]
  simp only [start, Nat.succ_sub_one, Nat.succ_mul]
  have hh := shifted (n := d) hi
  simp only [Bool.false_eq_true, and_false, ↓reduceIte] at hh ⊢
  omega

def diff (q : S × Q) (i : ℕ) (x : X) := F.score q.1 (B.ask q.2) i x

omit [Inhabited V] in
theorem trace_diff (q : S × Q) {i : ℕ} (hi : i ≤ r+1) :
    diff B F q i (trace B F q i) = 0 := F.zero _ _ _ hi

theorem bridge_drop (q : S × Q) {i : ℕ} (hi : i < r+1) {x : X} {a : P}
    (ok : F.valid i x a) :
    bonus B F q (gate B r (i+1) (F.next i x a) false a) ≤
      bonus B F q (gate B r i x true a) := by
  have cmp : diff B F q (i+1) (F.next i x a) < diff B F q i x ∨
      (diff B F q (i+1) (F.next i x a) = diff B F q i x ∧ a = B.ask q.2 (side i) ∧
       (F.next i x a = trace B F q (i+1) ↔ x = trace B F q i)) := F.compare _ _ _ _ _ hi ok
  by_cases hp : 0 < diff B F q i x
  · have hn : trace B F q i ≠ x := by
      intro e; rw [← e, trace_diff B F q hi.le] at hp; omega
    have h : bonus B F q (gate B r i x true a) = r*t := by
      simp only [diff] at *; simp [bonus, gate, hi.le, Ne.symm hn, hp]
    rw [h]; exact bonus_le _ _ _ _
  by_cases hm : diff B F q (i+1) (F.next i x a) < 0
  · have hn : trace B F q (i+1) ≠ F.next i x a := by
      intro e; rw [← e, trace_diff B F q hi] at hm; omega
    simp only [diff] at *; simp [bonus, gate, show i+1 ≤ r+1 from hi, Ne.symm hn, not_lt.mpr hm.le]
  obtain ⟨he, ha, hx⟩ := cmp.resolve_left (by omega)
  by_cases h : x = trace B F q i
  · have hy := hx.mpr h
    rw [hy, h, ha, ← B.enter i q.2, bonus_gate B F q hi, B.enter, ← B.exit,
      bonus_gate B F q hi.le, shifted hi]
    simp
  · have hn := mt hx.mp h
    simp only [diff] at *; simp [bonus, gate, show i+1 ≤ r+1 from hi, hn, he, hp]

end
end Hierarchy.Hop.Outer
