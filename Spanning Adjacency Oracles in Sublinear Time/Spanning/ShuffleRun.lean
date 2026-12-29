import Spanning.ShuffleArray
import Spanning.ShufflePrefix

namespace Spanning.Shuffle
variable {V : Type} {xs : List V} {a : ℕ → ℕ} {b : ℕ} {f : ℕ → Option V}

structure Report (V : Type) where
  out : List V
  mem : ℕ → ℕ
  queries : ℕ

/-- At each step, access one list entry at the position given by
the current scratch array. Restore each overwritten cell on return. -/
def read (f : ℕ → Option V) (a : ℕ → ℕ) (b : ℕ) (stop : V → Bool) : List ℕ → Report V
| [] => ⟨[],a,0⟩
| i::is =>
  let old := a (b+i)
  match f old with
  | none => ⟨[],a,1⟩
  | some x =>
    if stop x then ⟨[x],a,1⟩ else
      let q := read f (step a b i) (b+1) stop is
      ⟨x::q.out,Function.update q.mem (b+i) old,1+q.queries⟩

def through (stop : V → Bool) : List V → List V
| [] => []
| x::xs => if stop x then [x] else x::through stop xs

theorem read_ok (h : Mirrors f a b xs) (stop : V → Bool) {t : List ℕ}
    (ok : t ∈ rolls xs.length xs.length) (k : ℕ) :
    let q := read f a b stop (t.take k)
    q.out = through stop ((emit xs t).take k) ∧ q.mem = a ∧ q.queries = q.out.length := by
  induction k generalizing a b xs t with
  | zero => simp [read,through]
  | succ k ih =>
    cases t with
    | nil => simp [read,emit,through]
    | cons i is =>
      have lim : i < xs.length ∧ is ∈ rolls (xs.length-1) (xs.length-1) := by
        cases xs with
        | nil => simp [rolls] at ok
        | cons x xs => exact roll_cons.mp ok
      have e := ih (h.shift lim.1) (t := is) (by rw [advance_length]; exact lim.2)
      dsimp only at e
      simp only [List.take_succ_cons,read,h i lim.1,emit,dite_eq_left lim.1,through]
      split
      · simp
      · simp [e.1,e.2.1,e.2.2,reset,Nat.add_comm]

end Spanning.Shuffle
