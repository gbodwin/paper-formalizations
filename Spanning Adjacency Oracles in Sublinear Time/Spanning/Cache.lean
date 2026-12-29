import Spanning.Ports

namespace Spanning.Random.Port
open Sampling Sampling.Machine
variable {n k : ℕ} {A : Type}

def pad : {k : ℕ} → Tree n A k → Tree n A (k+1)
| _, .done y => .done y
| _+1, .call p f => .call p fun z => pad (f z)

theorem pad_eq (I : Input n) (T : Tree n A k) : (pad T).run I = T.run I := by
  induction T with
  | done => rfl
  | call p f ih =>
    rw [pad,Tree.run,Tree.run,ih]

def cache (next : (Vertex n → ℕ) → Tree n A k) :
    (xs : List (Vertex n)) → (Vertex n → ℕ) → Tree n A (k+xs.length)
| [], d => next d
| x::xs, d => .call (.degree x) fun z => cache next xs (Function.update d x z)

theorem cache_eq (I : Input n) (next : (Vertex n → ℕ) → Tree n A k)
    (xs : List (Vertex n)) (d : Vertex n → ℕ) (h : ∀ x, x ∉ xs → d x = I.degree x) :
    (cache next xs d).run I =
      ((next I.degree).run I |>.1,((next I.degree).run I).2 + xs.length) := by
  induction xs generalizing d with
  | nil =>
    have e : d = I.degree := funext fun x => h x (by simp)
    rw [cache,e]
    rfl
  | cons x xs ih =>
    rw [cache,Tree.run,ih]
    · rfl
    intro y hy
    by_cases eq : y = x
    · subst y
      exact Function.update_self .. 
    · rw [Function.update_of_ne eq]
      exact h y (by simp [eq,hy])

def degrees (next : (Vertex n → ℕ) → Tree n A k) :=
  cache next (List.finRange n) (fun _ => 0)

theorem degrees_eq (I : Input n) (next : (Vertex n → ℕ) → Tree n A k) :
    (degrees next).run I = (((next I.degree).run I).1,((next I.degree).run I).2 + n) := by
  rw [degrees,cache_eq _ _ _ _ (by simp),List.length_finRange]

end Spanning.Random.Port
