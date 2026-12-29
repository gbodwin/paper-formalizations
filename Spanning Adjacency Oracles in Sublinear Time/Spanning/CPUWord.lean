import Spanning.Scalar

namespace Spanning.Memory.CPU
open Random Sampling.Machine
variable {j w b : ℕ}

/-- Read from high bit down. The block is a view into the random tape.
Each bit uses a pointer decrement, load, doubling, addition and control. -/
def word : (b : ℕ) → Block b → Task ℕ
| 0, _ => ⟨0,1⟩
| k+1, a => do
  let x ← word k (fun i => a i.succ)
  let _ ← sub (k+1) 1
  let bit ← load a 0
  let y ← add x x
  iterate
  add y (if bit then 1 else 0)

theorem word_spec (b : ℕ) (a : Block b) :
    (word b a).val = number b a ∧ (word b a).steps = 7*b+1 := by
  induction b with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨eq,c⟩ := ih (fun i => a i.succ)
    simp only [word,seq_val,seq_steps,load,sub,add,iterate,eq,c,number]
    constructor <;> omega

/-- An attempted row uses two comparisons and branches, two operations
for its tape offset, and a register test to preserve the first success. -/
def search (m : ℕ) (a : Rect j b) : ℕ → Task (Option ℕ)
| 0 => ⟨none,1⟩
| k+1 =>
  let q := search m a k
  match q.val with
  | some i => ⟨some i,q.steps+4⟩
  | none =>
    if h : k < j then
      let u := word b (a ⟨k,h⟩)
      ⟨if u.val < m then some u.val else none,q.steps+u.steps+10⟩
    else ⟨none,q.steps+6⟩

theorem search_spec (m : ℕ) (a : Rect j b) (k : ℕ) :
    (search m a k).val = (lanes m a k).1 ∧
    (search m a k).steps ≤ k*(7*b+11)+1 := by
  induction k with
  | zero => exact ⟨rfl,by simp [search]⟩
  | succ k ih =>
    rw [search,lanes,Nat.succ_mul k]
    simp only [ih.1]
    have le := ih.2
    cases (lanes m a k).1 with
    | some i => exact ⟨rfl,by dsimp only; omega⟩
    | none =>
      dsimp only
      split
      · simp only [loadWord_eq,(word_spec _ _).1,(word_spec _ _).2]
        exact ⟨trivial,by omega⟩
      · exact ⟨rfl,by dsimp only; omega⟩

def decode (m : ℕ) (a : Rect j w) : Task (Option ℕ) :=
  let z := doubleLoop m w 0 1
  match z.val with
  | none => ⟨none,z.steps+1⟩
  | some k =>
    if h : k ≤ w then
      let y := search m (trim h a) j
      ⟨y.val,z.steps+3+y.steps⟩
    else ⟨none,z.steps+3⟩

theorem decode_spec (m : ℕ) (a : Rect j w) :
    (decode m a).val = choose m a ∧
      (decode m a).steps ≤ 7*w+6+j*(7*w+11) := by
  rw [← (chooser_ok m a).1]
  obtain ⟨eq,c⟩ := double_correct m w 0 1
  simp only [decode,chooser,width,eq]
  cases h : (findWidth m w 0 1).1 with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some k =>
    dsimp only
    split
    · rename_i le
      obtain ⟨e,t⟩ := search_spec m (trim le a) j
      have u := Nat.mul_le_mul_left j (show 7*k+11 ≤ 7*w+11 by omega)
      exact ⟨e,by dsimp only; omega⟩
    · exact ⟨rfl,by dsimp only; omega⟩

end Spanning.Memory.CPU
