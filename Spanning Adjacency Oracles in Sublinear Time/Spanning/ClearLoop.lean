import Spanning.FiniteBankUpper

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ} {A D : Type}

structure PairMem (L : ℕ) (A D : Type) where
  left : W L → A
  right : W L → D

/-- The first k cells in a pair of arrays. A loop iteration accounts
for the two stores, increment, comparison and conditional jump. -/
def wipe (P : PairMem L A D) (x : A) (y : D) : ℕ → CPU.Task (PairMem L A D)
| 0 => ⟨P,2⟩
| k+1 =>
  let t := wipe P x y k
  let p := enc L k
  ⟨⟨Function.update t.val.left p x,Function.update t.val.right p y⟩,t.steps+5⟩

theorem wipe_cost (P : PairMem L A D) (x : A) (y : D) (k : ℕ) :
    (wipe P x y k).steps = 5*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [wipe,ih];omega

theorem wipe_read (P : PairMem L A D) (x : A) (y : D) (k : ℕ)
    (i : W L) (lt : i.val < k) :
    (wipe P x y k).val.left i = x ∧ (wipe P x y k).val.right i = y := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i = enc L k
    · simp only [wipe,e,Function.update_self];exact ⟨trivial,trivial⟩
    · have ne : i.val ≠ k := fun t => e (read_back t)
      simp only [wipe,Function.update_of_ne e]
      exact ih (by omega)

theorem wipe_index (k : ℕ) (bound : Fits L k) :
    ∀ i < k, (enc L i).val = i ∧
      (plus (enc L i) (enc L 1)).val = i+1 := by
  intro i lt
  have e := exact_enc (smaller bound lt.le)
  exact ⟨e,by rw [plus_eq (by rw [e,one];exact smaller bound lt),e,one]⟩

end Spanning.Memory.Register
