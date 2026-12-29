import Spanning.JointCount

/-! Typed scalar operations for the local maintenance loops in Section 2.
A computation returns its mathematical result and an instruction count.
Assignments to distinct fields use separate arrays. The flattened
representation of a row and column uses multiply, add, then load/store. -/
namespace Spanning.Memory.CPU
open Sampling Random
variable {A B I : Type} {n L : ℕ}

structure Task (A : Type) where
  val : A
  steps : ℕ

def ret (x : A) : Task A := ⟨x,0⟩

def seq (x : Task A) (g : A → Task B) : Task B :=
  let y := g x.val
  ⟨y.val,x.steps+y.steps⟩

instance : Pure Task := ⟨ret⟩
instance : Bind Task := ⟨seq⟩

@[simp] theorem ret_val (x : A) : (pure x : Task A).val = x := rfl
@[simp] theorem ret_steps (x : A) : (pure x : Task A).steps = 0 := rfl
@[simp] theorem seq_val (x : Task A) (g : A → Task B) : (x >>= g).val = (g x.val).val := rfl
@[simp] theorem seq_steps (x : Task A) (g : A → Task B) :
    (x >>= g).steps = x.steps+(g x.val).steps := rfl

def load (a : I → A) (i : I) : Task A := ⟨a i,1⟩
def store [DecidableEq I] (a : I → A) (i : I) (x : A) : Task (I → A) :=
  ⟨Function.update a i x,1⟩
def add (x y : ℕ) : Task ℕ := ⟨x+y,1⟩
def sub (x y : ℕ) : Task ℕ := ⟨x-y,1⟩
def lt (x y : ℕ) : Task Bool := ⟨decide (x<y),1⟩
def jump : Task Unit := ⟨(),1⟩
def test (x : Bool) : Task Bool := ⟨x,1⟩
def iterate : Task Unit := ⟨(),3⟩

def address (n i x : ℕ) : Task ℕ := ⟨i*n+x,2⟩

theorem address_safe (n i x L : ℕ) (a : i < L) (b : x < n) :
    (address n i x).val < L*n := by
  have t := Nat.mul_le_mul_right n a
  rw [Nat.succ_mul] at t
  change i*n+x < L*n
  omega

theorem address_inj {i x j y : ℕ} (hx : x < n) (hy : y < n)
    (e : (address n i x).val = (address n j y).val) : i = j ∧ x = y := by
  change i*n+x = j*n+y at e
  rcases lt_trichotomy i j with h|h|h
  · have t := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at t
    omega
  · subst i; exact ⟨rfl,by omega⟩
  · have t := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at t
    omega

/-- Compare the current power with m. A failed test decrements the
remaining budget, doubles the power, increments k, and branches. -/
def doubleLoop (m : ℕ) : ℕ → ℕ → ℕ → Task (Option ℕ)
| 0, k, a => do
    let low ← lt a m
    let b ← test low
    pure (if b then none else some k)
| t+1, k, a => do
    let low ← lt a m
    let b ← test low
    if b then
      let i ← add k 1
      let v ← add a a
      iterate
      doubleLoop m t i v
    else pure (some k)

theorem double_correct (m t k a : ℕ) :
    (doubleLoop m t k a).val = (findWidth m t k a).1 ∧
    (doubleLoop m t k a).steps ≤ 7*t+2 := by
  induction t generalizing k a with
  | zero =>
    by_cases h : a < m
    · simp [doubleLoop,findWidth,lt,test,h,not_le.mpr h]
    · simp [doubleLoop,findWidth,lt,test,h,le_of_not_gt h]
  | succ t ih =>
    by_cases h : a < m
    · obtain ⟨eq,le⟩ := ih (k+1) (a+a)
      simp only [doubleLoop,findWidth,seq_val,seq_steps,lt,test,add,iterate,
        decide_eq_true_eq,h,ite_true,not_le.mpr h,ite_false,eq]
      exact ⟨trivial,by omega⟩
    · simp [doubleLoop,findWidth,lt,test,h,le_of_not_gt h]

end Spanning.Memory.CPU
