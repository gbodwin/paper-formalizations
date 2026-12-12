import OnlineReachabilityPreservers.DualBoxIncidence
import OnlineReachabilityPreservers.LiftedBoxPower

/-! Use the transposed incidence construction at the original averages. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.DualBox
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ}

/-- The transposed construction has exactly the prescribed regular degrees.
There is no loss from pruning or from exchanging the budgets. -/
theorem frozen {h a : ℕ}
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (enough : frozenLowerWidth M p ≤ (a+1)^h)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let modulus := liftedBoxModulus degree h a
            degree*modulus ≤ p ∧ width*modulus ≤ n) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) 3 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let modulus := liftedBoxModulus degree h a
  obtain ⟨degreeTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨widthTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have degreePos : 0 < degree := zero_lt_two.trans_le degreeTwo
  have widthPos : 0 < width := zero_lt_two.trans_le widthTwo
  have modulusPos : 0 < modulus := by dsimp [modulus,liftedBoxModulus]; positivity
  obtain ⟨base,distinct,valid,free,_,degrees,_⟩ := rows degreeTwo widthTwo enough le_rfl
  have massFit : width*(degree*modulus) ≤ M := (Nat.mul_le_mul_left width room.1).trans upperI
  have nonempty (i) : base i ≠ [] := by
    intro empty
    have same := (valid i).2
    rw [empty,List.length_nil] at same
    omega
  exact frozen_of_compatible_regular_path_block base distinct
    (fun i => ⟨nonempty i,(valid i).1⟩) free (fun i => (valid i).2) degrees
    (Nat.mul_pos widthPos modulusPos) (Nat.mul_pos degreePos modulusPos) widthPos room.2 room.1
    massFit lowerV lowerI (upperV.trans (by omega)) (upperI.trans (by omega))

/-- The power test in reverse order gives the four starting-average bounds
for full exclusion through three, also when the reference is a half maximum. -/
theorem reverse_power (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (range : LiftedPowerRange p n M) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) 3 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨h,pos,power⟩ := range
  have cap {b : ℕ} (dense : 8*b ≤ M) : (8*b)*frozenLowerWidth M b ≤ 3*M := by
    unfold frozenLowerWidth
    have floor := Nat.div_mul_le_self (M-1) (4*b)
    calc
      _ = 2*(((M-1)/(4*b))*(4*b))+8*b := by ring
      _ ≤ 3*M := by omega
  obtain ⟨a,enough,limit⟩ := lifted_box_choose_alphabet
    (frozenLowerWidth_bounds hn denseV).1 (frozenLowerWidth_bounds hp denseP).1 pos
  apply frozen hn hp denseV denseP enough
  apply lifted_box_dimension_room hp hn pos (cap denseV) (cap denseP) limit
  rw [show h*(h+1)+(h+2)+h=(h+1)*(h+2) by ring,
    show h+2+h=2*h+2 by omega,show h*(h+1)+h=h*(h+2) by ring,mul_pow,← mul_assoc]
  refine (Nat.mul_le_mul_left _ power).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (lifted_box_dimension_factor h))

end OnlineReachabilityPreservers.DualBox
