import Hierarchy.Track

/-! Interior stages contain copies of H. At stages zero and r+1 a single
terminal serves all labels at each location. Unused slots are isolated. -/
set_option autoImplicit false
namespace Hierarchy.Product
open Classical
noncomputable section
variable {P Q V S X : Type} {d t r : ℕ}
variable (B : Block P Q V d t) (F : Track B.ask S X (r+1))

abbrev Stage (X V : Type) (r : ℕ) := Fin (r+2) × X × Option V
def index (r i : ℕ) : Fin (r+2) := ⟨min i (r+1), by omega⟩
@[simp] theorem index_val {i : ℕ} (h : i ≤ r+1) : (index r i).val = i := min_eq_left h

def live (r i : ℕ) := 0 < i ∧ i ≤ r
def gate (r i : ℕ) (x : X) (b : Bool) (a : P) : Stage X V r :=
  (index r i, x, if live r i then some ((B.orient i).port b a) else none)

def start (d t r i : ℕ) := i * (r*t) + (i-1)*d
def dist (d t r : ℕ) := (r+1)*(r*t) + r*d

def localVal (r i : ℕ) (f : V → ℕ) (v : Option V) :=
  if live r i then v.elim 0 f else 0

def level (u : Stage X V r) := start d t r u.1 +
  localVal r u.1 (B.orient u.1).level u.2.2

def trace (q : S × Q) (i : ℕ) := F.pos q.1 q.2 i
def diff (q : S × Q) (i : ℕ) (x : X) := F.score q.1 q.2 i x

def bonus (q : S × Q) (u : Stage X V r) :=
  if trace B F q u.1 = u.2.1 then
    (u.1.val-1)*t + localVal r u.1 ((B.orient u.1).bonus q.2) u.2.2
  else if 0 < diff B F q u.1 u.2.1 then r*t else 0

theorem local_le {i n : ℕ} {f : V → ℕ} (hf : ∀ x, f x ≤ n) (v : Option V) :
    (i-1)*n + localVal r i f v ≤ i*n := by
  unfold localVal
  split
  · rename_i h
    have he : i*n = (i-1)*n + n := by
      rw [← Nat.succ_mul]; congr 1; unfold live at h; omega
    rw [he]; apply Nat.add_le_add_left
    cases v with
    | none => exact Nat.zero_le _
    | some x => exact hf x
  · simpa using Nat.mul_le_mul_right n (Nat.sub_le i 1)

theorem part_le {i n : ℕ} (hi : i ≤ r+1) {f : V → ℕ} (hf : ∀ x, f x ≤ n) (v : Option V) :
    (i-1)*n + localVal r i f v ≤ r*n := by
  by_cases k : i ≤ r
  · exact (local_le hf v).trans (Nat.mul_le_mul_right n k)
  · have e : i = r+1 := by omega
    subst i
    simp [localVal, live]

theorem level_le (u : Stage X V r) : level B u ≤ dist d t r := by
  have h : u.1.val ≤ r+1 := by omega
  unfold level start dist
  rw [Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (part_le h (B.orient _).bounded _)

theorem bonus_le (q : S × Q) (u : Stage X V r) : bonus B F q u ≤ r*t := by
  unfold bonus
  split
  · exact part_le (by omega) (B.orient _ |>.cap _) _
  · split <;> omega

theorem level_gate {i : ℕ} (hi : i ≤ r+1) (x : X) (b : Bool) (a : P) :
    level B (gate B r i x b a) = start d t r i + if live r i ∧ b then d else 0 := by
  by_cases k : live r i <;> simp [gate, level, localVal, hi, k, Block.ends]

theorem bonus_gate (q : S × Q) {i : ℕ} (hi : i ≤ r+1) (b : Bool) :
    bonus B F q (gate B r i (trace B F q i) b ((B.orient i).ask q.2 b)) =
      (i-1)*t + if live r i ∧ b then t else 0 := by
  by_cases k : live r i <;> simp [gate, bonus, localVal, hi, k, Block.atEnds]

theorem shifted {i n : ℕ} (h : i < r+1) :
    (i-1)*n + (if live r i ∧ true = true then n else 0) = i*n := by
  cases i with
  | zero => simp [live]
  | succ i => simp [live, show i+1 ≤ r by omega, Nat.succ_mul]

theorem bridge_rise {i : ℕ} (hi : i < r+1) (x y : X) (a : P) :
    level B (gate B r (i+1) y false a) = level B (gate B r i x true a) + r*t := by
  rw [level_gate B hi, level_gate B hi.le]
  simp only [start, Nat.succ_sub_one, Nat.succ_mul]
  have hh := shifted (n := d) hi
  simp only [Bool.false_eq_true, and_false, ↓reduceIte] at hh ⊢
  omega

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
      simp [bonus, gate, hi.le, hn, hp]
    rw [h]; exact bonus_le _ _ _ _
  by_cases hm : diff B F q (i+1) (F.next i x a) < 0
  · have hn : trace B F q (i+1) ≠ F.next i x a := by
      intro e; rw [← e, trace_diff B F q hi] at hm; omega
    simp [bonus, gate, show i+1 ≤ r+1 from hi, hn, not_lt.mpr hm.le]
  obtain ⟨he, ha, hx⟩ := cmp.resolve_left (by omega)
  by_cases h : x = trace B F q i
  · have hy := hx.mpr h
    rw [hy, h, ha, ← B.enter i q.2, bonus_gate B F q hi, B.enter, ← B.exit,
      bonus_gate B F q hi.le, shifted hi]
    simp
  · have hn := mt hx.mp h
    simp [bonus, gate, show i+1 ≤ r+1 from hi, Ne.symm hn, he, hp]

end
end Hierarchy.Product
