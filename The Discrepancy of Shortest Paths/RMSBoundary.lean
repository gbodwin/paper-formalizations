import PathDiscrepancy.Spectrum
import PathDiscrepancy.Keys
import PathDiscrepancy.Upper
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PathDiscrepancy.RMS
open Finset
universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]

namespace Boundary

theorem two_values (t : ℤ) :
    (1+t).natAbs^2 + (-1+t).natAbs^2 = 2*(t.natAbs^2+1) := by
  have h : ∀ x : ℤ, ((x.natAbs^2 : ℕ) : ℤ) = x^2 := by
    intro x
    simp [sq]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,h,h,Nat.cast_mul,Nat.cast_add,h]
  norm_num
  ring

def put (c : X → Bool) (x : X) (b : Bool) (z : X) := if z=x then b else c z

theorem step (Y R : Finset X) (x : X) (fresh : x ∉ Y) (c : X → Bool) (b : Bool) :
    linearAnswer (insert x Y) R (put c x b) =
      incidence R x * sign b + linearAnswer Y R c := by
  unfold linearAnswer
  rw [sum_insert fresh]
  congr 1
  · simp [put]
  · exact sum_congr rfl fun y hy => by
      have ne : y ≠ x := by rintro rfl; exact fresh hy
      simp [put,ne]

theorem half (Y R : Finset X) (x : X) (fresh : x ∉ Y) (c : X → Bool) :
    (linearAnswer (insert x Y) R (put c x true)).natAbs^2 +
      (linearAnswer (insert x Y) R (put c x false)).natAbs^2 =
        2*((linearAnswer Y R c).natAbs^2 + if x ∈ R then 1 else 0) := by
  rw [step _ _ _ fresh, step _ _ _ fresh]
  by_cases h : x ∈ R
  · simpa [incidence,h,sign] using two_values (linearAnswer Y R c)
  · simp [incidence,h,two_mul]

theorem average (P : Finset I) (row : I → Finset X) (Y : Finset X) :
    ∃ c, squares P row Y c ≤ ∑ i ∈ P, (Y ∩ row i).card := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨fun _ => true, by simp [squares,linearAnswer]⟩
  | @insert x Y fresh ih =>
    obtain ⟨c,hc⟩ := ih
    have counts (i : I) :
        (insert x Y ∩ row i).card = (Y ∩ row i).card + if x ∈ row i then 1 else 0 := by
      by_cases m : x ∈ row i
      · rw [insert_inter_of_mem m,card_insert_of_notMem (by simp [fresh])]
        simp [m]
      · simp [insert_inter_of_notMem m,m]
    have avg : squares P row (insert x Y) (put c x true) +
        squares P row (insert x Y) (put c x false) ≤
        2 * ∑ i ∈ P, (insert x Y ∩ row i).card := by
      unfold squares
      rw [← sum_add_distrib]
      simp_rw [half _ _ _ fresh, counts]
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _)
    by_cases h : squares P row (insert x Y) (put c x true) ≤
        ∑ i ∈ P, (insert x Y ∩ row i).card
    · exact ⟨_,h⟩
    · exact ⟨put c x false,by omega⟩

theorem hereditary (P : Finset I) (row : I → Finset X) (n : ℕ)
    (short : ∀ i ∈ P, (row i).card ≤ n) (Y : Finset X) :
    ∃ c, squares P row Y c ≤ P.card*n := by
  obtain ⟨c,h⟩ := average P row Y
  refine ⟨c,h.trans ?_⟩
  exact (sum_le_sum (s := P) (fun i hi =>
    (card_le_card (inter_subset_right (s₁ := Y) (s₂ := row i))).trans (short i hi))).trans_eq
      (by simp)

theorem no_linear (P : Finset I) (row : I → Finset X) (n K : ℕ)
    (pos : 0 < P.card) (big : K < n) (short : ∀ i ∈ P, (row i).card ≤ n) :
    ¬ ∃ Y : Finset X, ∀ c, P.card*n^2 ≤ K*squares P row Y c := by
  rintro ⟨Y,lower⟩
  obtain ⟨c,hc⟩ := hereditary P row n short Y
  have lt := Nat.mul_lt_mul_of_pos_right big (Nat.mul_pos pos (Nat.zero_le K |>.trans_lt big))
  have le := (lower c).trans (Nat.mul_le_mul_left K hc)
  rw [show P.card*n^2 = n*(P.card*n) by ring] at le
  exact (not_lt_of_ge le) lt

omit [DecidableEq X] in
theorem pairs_short (p : List X) : (pairs p).length ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    match p with
    | [] => exact Nat.zero_le _
    | _::_ => exact Nat.succ_le_succ ih

theorem simple_paths (P : Finset I) (S : Finset X) (p : I → List X)
    (inside : ∀ i ∈ P, (p i).toFinset ⊆ S) (simple : ∀ i ∈ P, (p i).Nodup)
    (K : ℕ) (pos : 0 < P.card) (big : K < S.card) :
    (¬ ∃ Y, ∀ c, P.card*S.card^2 ≤ K*squares P (fun i => (p i).toFinset) Y c) ∧
    (¬ ∃ Y, ∀ c, P.card*S.card^2 ≤ K*squares P (fun i => Edges.row (p i)) Y c) ∧
    (¬ ∃ Y, ∀ c, P.card*S.card^2 ≤ K*squares P (fun i => (pairs (p i)).toFinset) Y c) := by
  have len (i : I) (hi : i ∈ P) : (p i).length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup (simple i hi)]
    exact card_le_card (inside i hi)
  refine ⟨no_linear _ _ _ _ pos big (fun i hi => card_le_card (inside i hi)),
    no_linear _ _ _ _ pos big ?_, no_linear _ _ _ _ pos big ?_⟩
  · intro i hi
    rw [Edges.row,List.toFinset_card_of_nodup (Edges.simple (simple i hi)),Edges.edges,
        List.length_map]
    exact (pairs_short _).trans (len i hi)
  · intro i hi
    rw [List.toFinset_card_of_nodup (pairs_nodup (simple i hi))]
    exact (pairs_short _).trans (len i hi)

#print axioms simple_paths
#print axioms no_linear
end Boundary
end PathDiscrepancy.RMS

