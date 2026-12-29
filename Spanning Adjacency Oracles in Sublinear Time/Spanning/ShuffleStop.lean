import Spanning.ShuffleScan

namespace Spanning.Shuffle
open Scan Finset Multi Color
variable {n : ℕ} {I : Input n} {v : Vertex n} {t : List ℕ}

def test (F : Finset ℕ) (w : Vertex n → ℕ) (x : Vertex n) := decide (w x ∉ F)

theorem through_center (F : Finset ℕ) (w : Vertex n → ℕ) (xs : List (Vertex n)) :
    let ys := through (test F w) xs
    (ys.find? (test F w),ys.length) = untilCenter F w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only at ih ⊢
    by_cases b : w x ∉ F
    · simp [through,test,b,untilCenter]
    · have e := congrArg Prod.fst ih
      have g := congrArg Prod.snd ih
      dsimp only at e g
      have z : test F w x = false := by simp [test,b]
      simp [through,z,untilCenter,b,e,g,Nat.add_comm]

def search (I : Input n) (v : Vertex n) (t : List ℕ) (l j : ℕ) (w : Vertex n → ℕ) :=
  if w v ∉ excluded l j then (some v,0) else
    let f := test (excluded l j) w
    let q := read (I.entry v) id 0 f t
    (q.out.find? f,q.queries)

theorem search_eq (ok : t ∈ tapes I v) (l j : ℕ) (w : Vertex n → ℕ) {o : Rows n}
    (e : o v = listing I v t) : search I v t l j w = probeRows o l j w v := by
  rw [search,probeRows,e]
  split
  · rfl
  · have p := read_ok (identity I v) (test (excluded l j) w) ok
      (max t.length (emit (I.neighbors v) t).length)
    dsimp only at p ⊢
    rw [List.take_of_length_le (le_max_left ..),
      List.take_of_length_le (show (emit (I.neighbors v) t).length ≤ _ from le_max_right ..)] at p
    rw [p.2.2,p.1]
    exact through_center _ _ _

end Spanning.Shuffle
