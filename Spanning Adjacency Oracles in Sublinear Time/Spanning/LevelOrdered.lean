import Spanning.LevelRadix

namespace Spanning.Levels

def positions (b k : ℕ) (xs : List ℕ) :=
  (List.range' b k).filter fun i => decide (i ∈ xs)

theorem position_congr (b k : ℕ) (xs ys : List ℕ)
    (eq : ∀ i, b ≤ i → i < b+k → (i ∈ xs ↔ i ∈ ys)) :
    positions b k xs = positions b k ys := by
  unfold positions
  apply List.filter_congr
  intro i hi
  obtain ⟨x,xk,rfl⟩ := List.mem_range'.mp hi
  rw [one_mul]
  exact decide_eq_decide.mpr (eq _ (by omega) (by omega))

theorem sorted (h b : ℕ) (xs : List ℕ) (ok : ∀ i ∈ xs, b ≤ i ∧ i < b+2^h) :
    (radix b h xs).val = positions b (2^h) xs := by
  induction h generalizing b xs with
  | zero =>
    cases xs with
    | nil => simp [positions,radix]
    | cons i is =>
      have eq : i = b := by
        have := ok i List.mem_cons_self
        simp only [pow_zero] at this
        omega
      subst i
      simp [radix,positions]
  | succ h ih =>
    by_cases e : xs.isEmpty = true
    · have u := List.isEmpty_iff.mp e
      subst xs
      simp [radix,positions]
    let m := b+2^h
    have lo : ∀ i ∈ lowPart m xs, b ≤ i ∧ i < b+2^h := by
      intro i hi
      obtain ⟨u,w⟩ := List.mem_filter.mp hi
      exact ⟨(ok i u).1,of_decide_eq_true w⟩
    have hi : ∀ i ∈ highPart m xs, m ≤ i ∧ i < m+2^h := by
      intro i hi
      obtain ⟨u,w⟩ := List.mem_filter.mp hi
      have z := (ok i u).2
      rw [pow_succ] at z
      exact ⟨of_decide_eq_true w,by unfold m; omega⟩
    have a : positions b (2^h) (lowPart m xs) = positions b (2^h) xs := by
      apply position_congr
      intro i _ u
      simp [lowPart,m,u]
    have c : positions m (2^h) (highPart m xs) = positions m (2^h) xs := by
      apply position_congr
      intro i u _
      simp [highPart,u]
    rw [radix,ite_eq_right e]
    dsimp only
    rw [ih b _ lo,ih m _ hi,a,c]
    unfold positions m
    rw [← List.filter_append,List.range'_append_1,pow_succ,mul_two]

end Spanning.Levels
