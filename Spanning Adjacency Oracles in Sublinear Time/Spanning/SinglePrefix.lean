import Spanning.SingleBucket

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random
variable {b w m j k u : ℕ}

def agrees (x : Rect j w) (y : Rect k w) := ∀ i h t, x ⟨i,h⟩ = y ⟨i,t⟩

theorem lanes_prefix {x : Rect j w} {y : Rect k w} (m : ℕ) (p : agrees x y)
    (i : ℕ) (lo : i ≤ j) (hi : i ≤ k) :
    (lanes m x i).1 = (lanes m y i).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [lanes,ih (by omega) (by omega)]
    cases (lanes m y i).1 with
    | some => rfl
    | none =>
      have a : i < j := lo
      have c : i < k := hi
      simp only [dite_eq_left a,dite_eq_left c,p i a c]

theorem lanes_keep (x : Rect j w) (m : ℕ) {i k u : ℕ} (le : i ≤ k)
    (h : (lanes m x i).1 = some u) : (lanes m x k).1 = some u := by
  induction k,le using Nat.le_induction with
  | base => exact h
  | succ k _ ih => simp only [lanes,ih]

theorem choose_keep {x : Rect j w} {y : Rect k w} (le : j ≤ k) (p : agrees x y)
    (h : Random.choose m x = some u) : Random.choose m y = some u := by
  by_cases t : Nat.clog 2 m ≤ w
  · have e (l : ℕ) (z : Rect l w) :
        Random.choose m z = (lanes m (trim t z) l).1 := by
      rw [Random.choose,dite_eq_left t,(lanes_correct ..).1,Random.select,Option.map_map]
      rfl
    rw [e] at h ⊢
    have z : agrees (trim t x) (trim t y) := by
      intro i h g
      funext q
      exact congrFun (p i h g) _
    apply lanes_keep _ _ le
    rwa [← lanes_prefix m z j le_rfl le]
  · simp [Random.choose,t] at h

end Spanning.Memory.Single
