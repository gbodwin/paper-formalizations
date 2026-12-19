import OnlineReachabilityPreservers.ShoreWeightedCleaning

/-! Weights concentrated at the first vertex can pass the test
when every constant weight fails on the same source. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore.Example
open Finset HalfCrossing Comparison
local notation "Before" => SourceAudit.BeforeIn

def tri : Family 3 3 := ![[0,2],[0,1],[1,2]]

set_option synthInstance.maxSize 1000 in
theorem linear : Unique tri := by
  have all : ∀ i j x y, i ≠ j → x ∈ tri i → x ∈ tri j → y ∈ tri i → y ∈ tri j → x = y := by
    decide
  exact fun ⦃i j x y⦄ => all i j x y

theorem valid : LiteralHalf 6 tri := by
  refine ⟨?_,by decide,?_⟩
  · unfold Function.Injective
    decide
  intro k _ b early
  have up : ∀ i x y, Before tri i x y → x < y := by unfold SourceAudit.BeforeIn; decide
  have inc : StrictMono b.vertex :=
    Fin.strictMono_iff_lt_succ.mpr fun i => up _ _ _ (b.arcStep i)
  have bad : ∀ i j x y z, Before tri i x z → Before tri j y z → x ≤ y → ¬ j < i := by
    unfold SourceAudit.BeforeIn
    decide
  have last := b.arcStep (Fin.last k)
  rw [Fin.succ_last] at last
  exact bad _ _ _ _ _ b.riverStep last (inc.monotone (Fin.zero_le _)) early

theorem room (c : Fin 3 → ℕ) : capacity tri c = c 1 + 2*c 2 := by
  have eq : ∀ x, direct tri x = univ.filter (fun z => x ≤ z) := by
    intro x
    ext z
    simp only [direct,mem_insert,mem_filter,mem_univ,true_and]
    revert x z
    unfold SourceAudit.BeforeIn
    decide
  have a : (direct tri 0).card = 3 := by rw [eq];decide
  have b : (direct tri 1).card = 2 := by rw [eq];decide
  have d : (direct tri 2).card = 1 := by rw [eq];decide
  simp [capacity,Fin.sum_univ_succ,a,b,d]
  omega

theorem bill (c : Fin 3 → ℕ) (T : ℕ) : clipped tri 2 c T = min T (c 0) := by

  have tail : tails tri (1,1) = {2} := by
    ext z
    simp only [tails,mem_filter,mem_univ,true_and,mem_singleton]
    revert z
    unfold SourceAudit.BeforeIn
    decide
  have first : ∀ x, opening tri 2 x (1,1) ↔ x = 0 := by
    unfold opening SourceAudit.BeforeIn block
    decide
  have yes : charge tri 2 c (1,1) = c 0 := by simp [charge,tail,first]
  have no : ∀ i y x j z, (i,y) ≠ ((1,1) : Fin 3 × Fin 3) →
      Before tri i x y → i ≠ j → ¬ Before tri j y z := by
    have ends : ∀ i x y, Before tri i x y → (i = 1 ∧ y = 1) ∨ y = 2 := by
      unfold SourceAudit.BeforeIn
      decide
    have terminal : ∀ j z, ¬ Before tri j 2 z := by unfold SourceAudit.BeforeIn; decide
    intro i y x j z ne xy _ yz
    rcases ends _ _ _ xy with ⟨rfl,rfl⟩ | rfl
    · exact ne rfl
    exact terminal j z yz
  classical
  have low (t : Fin 3 × Fin 3) (ne : t ≠ (1,1)) : charge tri 2 c t = 0 := by
    apply sum_eq_zero
    intro x _
    split
    · next on =>
        have empty : tails tri t = ∅ := by
          refine eq_empty_of_forall_notMem fun z h => ?_
          obtain ⟨j,ij,yz⟩ := (mem_filter.mp h).2
          exact no _ _ _ _ _ ne on.1 ij yz
        simp [empty]
    rfl
  unfold clipped
  rw [sum_eq_single_of_mem (1,1) (mem_pieceIncidences.mpr ⟨mem_univ _,by decide⟩)
    (fun t _ ne => by rw [low t ne];simp),yes]

theorem separation : WeightedTest tri 6 ∧ ∀ a T r : ℕ, 0 < T →
    r * clipped tri (mass tri/3) (fun _ => a) T <
      mass tri*T + r * capacity tri (fun _ => a) := by
  have len : mass tri = 6 := by decide
  constructor
  · refine ⟨tri,fun _ => List.Sublist.refl _,linear,fun x => if x = 0 then 1 else 0,1,by decide,?_⟩
    rw [len,show 6/3 = 2 by decide,room,bill]
    decide
  intro a T r pt
  rw [len,show 6/3 = 2 by decide,room,bill]
  have le := Nat.mul_le_mul_left r (min_le_right T a)
  rw [mul_add]
  omega

end OnlineReachabilityPreservers.Shore.Example
