import Spanning.Doubling

namespace Spanning.Random
open Sampling.Machine
variable {j w b : ℕ}

/-- Count bit loads, shifts, and additions for a single binary word. -/
def loadWord : (b : ℕ) → Block b → ℕ × ℕ
| 0, _ => (0,0)
| k+1, a =>
  let p := loadWord k (fun i => a i.succ)
  (2*p.1+(if a 0 then 1 else 0),p.2+3)

theorem loadWord_eq (b : ℕ) (a : Block b) :
    loadWord b a = (number b a,3*b) := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [loadWord,number,ih,Nat.mul_succ]

/-- The first accepted integer is kept in a register. The counter here
measures bit loads, shifts, additions, register tests and comparison
to m. Loop control and indexing are separate. -/
def lanes (m : ℕ) (a : Rect j b) : ℕ → Option ℕ × ℕ
| 0 => (none,0)
| k+1 =>
  let z := lanes m a k
  match z.1 with
  | some x => (some x,z.2+1)
  | none =>
    if h : k < j then
      let y := loadWord b (a ⟨k,h⟩)
      (if y.1 < m then some y.1 else none,z.2+y.2+2)
    else (none,z.2+1)

theorem lanes_correct (m k : ℕ) (a : Rect j b) :
    (lanes m a k).1 =
      (inspect (fun i => decide (number b (a i) < m)) k).map (fun i => number b (a i)) ∧
    (lanes m a k).2 ≤ k*(3*b+2) := by
  induction k with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨eq,cap⟩ := ih
    rw [lanes,inspect,Nat.succ_mul]
    dsimp only
    rw [eq]
    cases old : inspect (fun i => decide (number b (a i) < m)) k with
    | some i => exact ⟨rfl,by dsimp only [Option.map_some]; omega⟩
    | none =>
      simp only [Option.map_none]
      by_cases h : k < j
      · rw [dite_eq_left h,dite_eq_left h,loadWord_eq]
        simp only [decide_eq_true_eq]
        split <;> exact ⟨rfl,by omega⟩
      · rw [dite_eq_right h,dite_eq_right h]
        exact ⟨rfl,by omega⟩

def chooser (m : ℕ) (a : Rect j w) : Option ℕ × ℕ :=
  let z := width m w
  match z.1 with
  | none => (none,z.2)
  | some b =>
    if h : b ≤ w then
      let y := lanes m (trim h a) j
      (y.1, z.2 + y.2)
    else (none,z.2)

theorem chooser_ok (m : ℕ) (a : Rect j w) :
    (chooser m a).1 = choose m a ∧ (chooser m a).2 ≤ w+j*(3*w+2) := by
  obtain ⟨z,le⟩ := width_eq m w
  simp only [chooser,z,choose]
  by_cases h : Nat.clog 2 m ≤ w
  · simp only [ite_eq_left h,dite_eq_left h]
    obtain ⟨e,c⟩ := lanes_correct m j (trim h a)
    refine ⟨?_,Nat.add_le_add le (c.trans (Nat.mul_le_mul_left _ (by omega)))⟩
    rw [e,select,Option.map_map]
    rfl
  · simp only [ite_eq_right h,dite_eq_right h]
    exact ⟨trivial,le.trans (Nat.le_add_right ..)⟩

end Spanning.Random
