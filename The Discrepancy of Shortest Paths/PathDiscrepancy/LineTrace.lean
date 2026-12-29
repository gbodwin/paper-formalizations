import PathDiscrepancy.Normalized

/-! The approved point-line correction. The matrix is the full incidence
matrix of the stated system. Lengths need only be comparable. -/
namespace PathDiscrepancy.PointLine
open Finset
variable {V I : Type*} [DecidableEq V] {P : Finset I} {S : Finset V}
  {row : I → Finset V} {d C : ℕ}

structure Regular (P : Finset I) (S : Finset V) (row : I → Finset V) (d C : ℕ) : Prop where
  equal : P.card = S.card
  size : P.card ≤ C*d^3
  inside : ∀ i ∈ P, row i ⊆ S
  lengths : ∀ i ∈ P, d ≤ (row i).card ∧ (row i).card ≤ C*d
  degree : ∀ x ∈ S, gram P (bitMatrix row) x x ≤ C*d
  once : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → gram P (bitMatrix row) x y ≤ 1

theorem Regular.first (h : Regular P S row d C) :
    traceOne P S row = ∑ i ∈ P, (row i).card := by
  unfold traceOne gram
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_subset (h.inside i hi) (fun x _ hn => by simp [bitMatrix, hn])]
  calc
    _ = ∑ _x ∈ row i, (1:ℕ) := sum_congr rfl fun x hx => by simp [bitMatrix,hx]
    _ = _ := by simp

theorem Regular.low (h : Regular P S row d C) :
    P.card*d ≤ traceOne P S row := by
  rw [h.first]
  exact le_trans (le_of_eq (show P.card*d = ∑ _i ∈ P, d by simp))
    (sum_le_sum fun i hi => (h.lengths i hi).1)

theorem Regular.second (h : Regular P S row d C) :
    traceTwo P S row ≤ traceOne P S row * (2*C*d) := by
  rw [traceTwo,trace_square,h.first,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_subset (h.inside i hi) (fun u _ hn => by simp [bitMatrix,hn])]
  apply le_trans _ (le_of_eq (show (∑ _u ∈ row i, 2*C*d) = (row i).card*(2*C*d) by simp))
  refine sum_le_sum fun u hu => ?_
  rw [← sum_subset (h.inside i hi) (fun v _ hn => by simp [bitMatrix,hn])]
  calc
    _ ≤ ∑ v ∈ row i, ((if u = v then C*d else 0) + 1) := by
      apply sum_le_sum
      intro v hv
      rw [show bitMatrix row i u = 1 by simp [bitMatrix,hu],
        show bitMatrix row i v = 1 by simp [bitMatrix,hv],one_mul,one_mul]
      by_cases eq : u = v
      · subst v
        simp only [↓reduceIte]
        exact (h.degree _ (h.inside _ hi hu)).trans (Nat.le_succ _)
      simpa only [eq,↓reduceIte,zero_add] using h.once _ (h.inside _ hi hu) _ (h.inside _ hi hv) eq
    _ = C*d + (row i).card := by simp [sum_add_distrib,hu]
    _ ≤ 2*C*d := by rw [mul_assoc,two_mul]; exact Nat.add_le_add_left (h.lengths i hi).2 _

end PathDiscrepancy.PointLine
