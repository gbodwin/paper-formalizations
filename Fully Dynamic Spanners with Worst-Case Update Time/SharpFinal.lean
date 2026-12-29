import SharpWidth
namespace DynamicSpanners.Sharp.Last
open Finset

theorem budget {k l C s : ℕ} (high : 652 ≤ k) (eqn : l = 3*k)
    (width : Rounds l (P l) s) (c : C ≤ L l) :
    C * root l * L l^4 < s / 2 := by
  have big : 128 ≤ l := by omega
  have a := (slack big).1
  have b : 3*C ≤ L l^3 := by
    rw [show L l^3=L l^2*L l from Nat.pow_succ _ _]
    exact Nat.mul_le_mul (by have e : L l ≤ L l^2 := Nat.le_self_pow (by decide) _; omega) c
  have t := Nat.mul_le_mul_right (root l*L l^4) b
  rw [show L l^3*(root l*L l^4) = root l*L l^7 by ring,
      show 3*C*(root l*L l^4)=3*(C*root l*L l^4) by ring] at t
  have p : 1 < root l*L l^7 := by
    have b := (plenty big c).2
    exact lt_of_lt_of_le b (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have := excess high eqn width
  omega

/-- A fixed, oblivious star stream fits the first group. Insert A, then B,
then delete A in reverse order. The event is just an initial neighborhood
hit. The expensive edit may depend on S. Both pre- and post-degrees exceed
the target number of outgoing-neighbor iterations. -/
theorem failure45 {k l C s d : ℕ} (high : 652 ≤ k) (eqn : l = 3*k)
    (width : Rounds l (P l) s) (threshold : Rounds l (Q l) d) (c : C ≤ L l) :
    let n := order l
    let p := s/2
    let cost := C*root l*L l^4
    n = root l^2 ∧ n.log2 = L l ∧ d < p ∧ cost < p ∧
    ∃ (u : Fin n) (A B : Finset (Fin n)), Disjoint A B ∧ u ∉ A ∪ B ∧
      A.card = p ∧ p ≤ B.card ∧ A.card+B.card = s ∧
      A.card+B.card+A.card ≤ 4*n^2 ∧
      ∀ S : Finset (Fin n), Hits (fan u A) S d → Scan u A B S p ∨ Scan u B A S p := by
  intro n p cost
  have big : 128 ≤ l := by omega
  have lim := balance high l eqn width threshold
  have size : 2*s ≤ n := width_small big lim.1
  have dp := threshold.1
  have sp := width.1
  have small : d < p := by unfold p; omega
  refine ⟨(square big).symm,Nat.log2_two_pow,small,budget high eqn width c,?_⟩
  let u : Fin n := ⟨0,by omega⟩
  let X := first s (univ.erase u)
  let A := first p X
  let B := X \ A
  have sub : A ⊆ X := first_sub .. 
  have xs : X.card = s := by
    rw [first_size,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have ac : A.card = p := by rw [first_size,xs]; unfold p; omega
  have bc : B.card = s-p := by rw [card_sdiff_of_subset sub,xs,ac]
  have dis : Disjoint A B := disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h
  have no : u ∉ X := fun h => (mem_erase.mp (first_sub _ _ h)).1 rfl
  have none : u ∉ A ∪ B := fun h => no (union_subset sub sdiff_subset h)
  have n2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  refine ⟨u,A,B,dis,none,ac,by unfold p at *; omega,by unfold p at *; omega,
    by unfold p at *; omega,?_⟩
  intro S hit
  apply forced ac.ge (by unfold p at *; omega) dis none
  have na : u ∉ A := fun h => no (sub h)
  have h := hit u (by rw [fan_nbr na,ac]; exact small)
  rwa [fan_nbr na] at h

end DynamicSpanners.Sharp.Last
