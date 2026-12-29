import Spanning.ShuffleCore

namespace Spanning.Shuffle
variable {V : Type} {xs : List V} {a : ℕ → ℕ} {b i : ℕ} {f : ℕ → Option V}

def Mirrors (f : ℕ → Option V) (a : ℕ → ℕ) (b : ℕ) (xs : List V) :=
  ∀ i, (h : i < xs.length) → f (a (b+i)) = some xs[i]

def step (a : ℕ → ℕ) (b i : ℕ) := Function.update a (b+i) (a b)

theorem reset (a : ℕ → ℕ) (b i : ℕ) :
    Function.update (step a b i) (b+i) (a (b+i)) = a := by
  simp [step]

theorem Mirrors.shift (h : Mirrors f a b xs) (ok : i < xs.length) :
    Mirrors f (step a b i) (b+1) (advance xs i) := by
  intro j hj
  cases xs with
  | nil => simp at ok
  | cons x xs =>
    have lim : j < xs.length := by simpa only [advance_length,List.length_cons,Nat.add_sub_cancel] using hj
    cases i with
    | zero =>
      rw [step,Function.update_of_ne (by omega : b+1+j ≠ b+0),
        show b+1+j=b+(j+1) by omega]
      exact h (j+1) (by simpa using lim)
    | succ i =>
      simp only [advance,List.getElem_set]
      split
      · rename_i e
        have u : b+1+j = b+(i+1) := by omega
        rw [step,u,Function.update_self]
        exact h 0 (by simp)
      · rename_i e
        have u : b+1+j ≠ b+(i+1) := by omega
        rw [step,Function.update_of_ne u,show b+1+j=b+(j+1) by omega]
        exact h (j+1) (by simpa using lim)

theorem bounded_step {n : ℕ} (ok : ∀ j < n, a j < n) (lt : b < n) :
    ∀ j < n, step a b i j < n := by
  intro j h
  by_cases e : j = b+i
  · rw [step,e,Function.update_self]
    exact ok _ lt
  · rw [step,Function.update_of_ne e]
    exact ok _ h

end Spanning.Shuffle
