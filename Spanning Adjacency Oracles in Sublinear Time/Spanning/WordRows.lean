import Spanning.ScalarOracle

namespace Spanning.Memory.Bounds
open Sampling
variable {n L b k : ℕ} {d : Vertex n → ℕ} {a : Index (Vertex n)}

/-- Even stale inverse slots remain in the array. No packed cell holds
a weight bigger than the number of scanned vertices times n. -/
structure Rows (a : Index (Vertex n)) (k : ℕ) : Prop where
  counts : ∀ i, (a i).count ≤ k
  weights : ∀ i, (a i).weight ≤ k*n
  positions : ∀ i x, (a i).pos x < n

theorem empty_rows (v : Vertex n) (hn : 2 ≤ n) :
    Rows (fun _ => Packed.empty v) 0 :=
  ⟨fun _ => le_rfl,fun _ => Nat.zero_le _,fun _ _ => by
    change 0 < n
    omega⟩

theorem Rows.increase (h : Rows a k) : Rows a (k+1) :=
  ⟨fun i => Nat.le.step (h.counts i),fun i => (h.weights i).trans
    (Nat.mul_le_mul_right n (Nat.le_succ k)),h.positions⟩

theorem patch_rows (h : Rows a k) {z : Patch (Vertex n)}
    (c : z.count ≤ k) (w : z.weight ≤ k*n) (s : z.slot < n) :
    Rows (applyPatch a z) k := by
  constructor
  · intro i
    by_cases t : i = z.bin
    · subst i; simpa [applyPatch] using c
    · simpa [applyPatch,t] using h.counts i
  · intro i
    by_cases t : i = z.bin
    · subst i; simpa [applyPatch] using w
    · simpa [applyPatch,t] using h.weights i
  · intro i x
    by_cases t : i = z.bin
    · subst i
      by_cases q : x = z.vertex
      · subst x; simpa [applyPatch] using s
      · simpa [applyPatch,q] using h.positions z.bin x
    · simpa [applyPatch,t] using h.positions i x

theorem insert_ok (h : Rows a k) (kn : k < n) (x : Vertex n) (p : d x < n) :
    Rows (edit true a d x) (k+1) := by
  rw [edit]
  split
  · exact h.increase
  · let i := Nat.log 2 (d x)
    have w := h.weights i
    simp only [ite_true]
    apply patch_rows h.increase
    · exact Nat.succ_le_succ (h.counts i)
    · rw [Nat.succ_mul]
      exact Nat.add_le_add w p.le
    · exact (h.counts i).trans_lt kn

theorem delete_ok (h : Rows a n) (d : Vertex n → ℕ) (x : Vertex n) :
    Rows (edit false a d x) n := by
  rw [edit]
  split
  · exact h
  · let i := Nat.log 2 (d x)
    simp only [Bool.false_eq_true,ite_false]
    apply patch_rows h
    · exact (Nat.sub_le ..).trans (h.counts i)
    · exact (Nat.sub_le ..).trans (h.weights i)
    · exact h.positions i x

theorem fill_rows (v : Live (Vertex n)) (base : Vertex n) (hn : 2 ≤ n)
    (p : ∀ x, d x < n) (b : ℕ) (xs : List (Vertex n)) (short : xs.length ≤ n) :
    Rows (fill v base d b xs) xs.length := by
  induction xs with
  | nil => exact empty_rows base hn
  | cons x xs ih =>
    rw [List.length_cons] at short
    have h := ih (by omega)
    rw [fill,List.length_cons]
    split
    · exact insert_ok h short x (p x)
    · exact h.increase

theorem remove_rows (c : Chain (Vertex n)) (d : Vertex n → ℕ) (k p : ℕ)
    (h : Rows a n) : Rows (remove c d k p a) n := by
  induction k generalizing p a with
  | zero => exact h
  | succ k ih => exact ih _ (delete_ok h d _)

end Spanning.Memory.Bounds
