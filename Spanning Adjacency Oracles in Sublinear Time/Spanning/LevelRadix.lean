import Spanning.LevelTrace

namespace Spanning.Levels
variable {b h : ℕ}

def lowPart (m : ℕ) (xs : List ℕ) := xs.filter fun i => decide (i < m)
def highPart (m : ℕ) (xs : List ℕ) := xs.filter fun i => decide (m ≤ i)

theorem split_len (m : ℕ) (xs : List ℕ) :
    (lowPart m xs).length+(highPart m xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold lowPart highPart at *
    rcases lt_or_ge x m with e|e
    · simp [e,not_le.mpr e]; omega
    · simp [e,not_lt.mpr e]; omega

/-- Sort the distinct sampled positions by a binary split. Empty
subtrees cost a single test. The split and concatenation are charged
per input element, with two branches of control per nonempty node. -/
def radix (b : ℕ) : ℕ → List ℕ → Memory.CPU.Task (List ℕ)
| 0,xs => if xs.isEmpty then ⟨[],1⟩ else ⟨[b],4⟩
| h+1,xs =>
  if xs.isEmpty then ⟨[],1⟩ else
    let m := b+2^h
    let l := radix b h (lowPart m xs)
    let r := radix m h (highPart m xs)
    ⟨l.val++r.val,l.steps+r.steps+24*xs.length+8⟩

theorem radix_steps (h b : ℕ) (xs : List ℕ) :
    (radix b h xs).steps ≤ 1+xs.length*(36*h+4) := by
  induction h generalizing b xs with
  | zero =>
    cases xs with
    | nil => simp [radix]
    | cons x xs => simp [radix]; omega
  | succ h ih =>
    cases xs with
    | nil => simp [radix]
    | cons x xs =>
      let m := b+2^h
      have e := Nat.add_le_add (ih b (lowPart m (x::xs))) (ih m (highPart m (x::xs)))
      rw [show 1+(lowPart m (x::xs)).length*(36*h+4)+(1+(highPart m (x::xs)).length*(36*h+4)) =
          2+((lowPart m (x::xs)).length+(highPart m (x::xs)).length)*(36*h+4) by ring,
        split_len,List.length_cons] at e
      simp only [radix,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.length_cons]
      unfold m at e
      linarith

end Spanning.Levels
