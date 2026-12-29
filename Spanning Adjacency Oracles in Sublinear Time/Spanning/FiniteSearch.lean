import Spanning.FiniteWidth

namespace Spanning.Memory.Register
open Bounds Random
variable {n L j b : ℕ}

def rows (m : W L) (a : Rect j b) : ℕ → CPU.Task (Option (W L))
| 0 => ⟨none,1⟩
| k+1 =>
  let q := rows m a k
  match q.val with
  | some i => ⟨some i,q.steps+4⟩
  | none =>
    if h : k < j then
      let u := loadBits L b (a ⟨k,h⟩)
      ⟨if u.val < m then some u.val else none,q.steps+u.steps+10⟩
    else ⟨none,q.steps+6⟩

theorem rows_eq (s : Space n L) {m : W L} {d : ℕ} (ok : Same m d)
    (a : Rect j b) (le : b ≤ L+L) (k : ℕ) : erase (rows m a k) = CPU.search d a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rows,CPU.search,← ih]
    simp only [erase]
    cases (rows m a k).val with
    | some y => rfl
    | none =>
      simp only [Option.map_none]
      by_cases h : k < j
      · obtain ⟨eq,c⟩ := load_bits s le (a ⟨k,h⟩)
        obtain ⟨e,t⟩ := CPU.word_spec b (a ⟨k,h⟩)
        have p := ok (number b (a ⟨k,h⟩)) ((Random.fits ..).le.trans
          (Nat.pow_le_pow_right (by decide) le))
        simp only [dite_eq_left h,Fin.lt_def,eq,c,e,t,p]
        split
        · simp only [Option.map_some,eq]
        · rfl
      · simp [h]

end Spanning.Memory.Register
