import ScalarRun
namespace GraphRegularity.Machine
open Cost
inductive Expr where
  | lit (x : ℚ)
  | binary (op : Op) (a b : Expr)
namespace Expr
def value : Expr → ℚ
  | .lit x => x
  | .binary op a b => eval op a.value b.value
def ops : Expr → ℕ
  | .lit _ => 0
  | .binary _ a b => a.ops+b.ops+1
def leaves (p : ℚ → Prop) : Expr → Prop
  | .lit a => p a
  | .binary _ a b => a.leaves p ∧ b.leaves p
def run (w : ℕ) : Expr → Timed Cell
  | .lit a => (rep a,0)
  | .binary op a b =>
    let u := run w a
    let v := run w b
    let t := compute w op u.1 v.1
    (t.1,u.2+v.2+t.2)

def width (n b : ℕ) := n*(b+1)+b
def Small (b : ℕ) := leaves fun q => Bits b (q:ℝ)
theorem valBits {b : ℕ} {e : Expr} (h : Small b e) :
    Bits (width e.ops b) (e.value:ℝ) := by
  induction e with
  | lit x => simpa [width,ops,value] using (show Bits b (x:ℝ) from h)
  | binary op a c ha hc =>
    have u := ha h.1
    have v := hc h.2
    have eq : width (a.ops+c.ops+1) b = width a.ops b + width c.ops b + 1 := by
      unfold width; ring
    rw [ops,eq,value]
    cases op
    · rw [eval,Rat.cast_add]; exact u.add v
    · rw [eval,Rat.cast_sub]; exact u.sub v
    · rw [eval,Rat.cast_mul]; exact (u.mul v).mono (by omega)
    · rw [eval,Rat.cast_div]; exact (u.div v).mono (by omega)

theorem run_ok {b w : ℕ} {e : Expr} (h : Small b e)
    (hw : width e.ops b ≤ w) :
    (run (w+1) e).1 = rep e.value ∧ (run (w+1) e).2 ≤ e.ops * scalarTime (w+1) := by
  induction e with
  | lit x => simp [run,ops,value]
  | binary op a c ha hc =>
    rw [ops] at hw
    have u : width a.ops b ≤ w := le_trans (by unfold width; gcongr; omega) hw
    have v : width c.ops b ≤ w := le_trans (by unfold width; gcongr; omega) hw
    obtain ⟨ea,ta⟩ := ha h.1 u
    obtain ⟨ec,tc⟩ := hc h.2 v
    obtain ⟨et,tt⟩ := compute_spec op (fits_bits ((valBits h.1).mono u)) (fits_bits ((valBits h.2).mono v))
    rw [run,ops,value]
    dsimp only
    rw [ea,ec,et,Nat.succ_mul,add_mul]
    exact ⟨rfl,Nat.add_le_add (Nat.add_le_add ta tc) tt⟩
def amount (w : ℕ) (e : Expr) : Timed (ℕ × ℕ) :=
  let t := run w e
  let q := rounds w t.1
  (q.1,t.2+q.2)

theorem amount_ok {b w : ℕ} {e : Expr} (h : Small b e)
    (hw : width e.ops b ≤ w) :
    (amount (w+1) e).1 = (⌊e.value⌋₊,⌈e.value⌉₊) ∧
      (amount (w+1) e).2 ≤ e.ops * scalarTime (w+1)+(8*(w+1)+4) := by
  obtain ⟨a,g⟩ := run_ok h hw
  obtain ⟨c,t⟩ := round_spec (fits_bits ((valBits h).mono hw))
  unfold amount; dsimp only; rw [a]
  exact ⟨c,Nat.add_le_add g t⟩

def sum : List Expr → Expr
  | [] => .lit 0
  | h::t => .binary .plus h (sum t)

theorem sum_value (l : List Expr) : (sum l).value = (l.map value).sum := by
  induction l with
  | nil => rfl
  | cons h t ih => rw [sum,value,eval,ih,List.map_cons,List.sum_cons]

theorem sum_bound {b k : ℕ} (l : List Expr)
    (h : ∀ e ∈ l, Small b e ∧ e.ops ≤ k) :
    Small b (sum l) ∧ (sum l).ops ≤ l.length * (k+1) := by
  induction l with
  | nil => exact ⟨by change Bits b ((0:ℚ):ℝ); rw [Rat.cast_zero]; exact Bits.zero,by simp [sum,ops]⟩
  | cons a t ih =>
    obtain ⟨ha,ua⟩ := h a (by simp)
    obtain ⟨ht,ut⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    exact ⟨⟨ha,ht⟩,by rw [sum,ops,List.length_cons,Nat.succ_mul]; omega⟩
end Expr
end GraphRegularity.Machine
