import Integrated

/- End of p.30, on the very same family of n·log₂ n distinct paths.
Only the independent trace theorem [45] is an argument. -/
namespace PathDiscrepancy.Grid.Dyadic.Net
open Finset

theorem selected_rate (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (trace : LarsenTrace.{0,0}) (a : ℕ) (ha : 5 ≤ a) :
    let k := 2^a
    let b := 20 + k*2 + a*2
    total k = 2^b ∧ ∃ d : Induced R k b, 2^b ≤ d.K.card ∧
      (d.P.image d.Q).card = total k*b ∧
      lowerWitness (d.P.image d.Q) d.K List.toFinset d.K.card
        (3*(1048576+1)^3*1024^2*(24*(65+2))^4*b^8) := by
  let k := 2^a
  let b := 20 + k*2 + a*2
  have large : 32 ≤ k := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  obtain ⟨eq,⟨d⟩⟩ := exact_induced R a ha
  obtain ⟨Y,sub,bad⟩ := d.selected_max large trace
  have atLeast := card_le_card d.sub
  rw [d.base,eq] at atLeast
  refine ⟨eq,d,atLeast,d.new_count,Y,sub,fun c => ?_⟩
  obtain ⟨i,hi,bound⟩ := bad c
  refine ⟨d.Q i,mem_image_of_mem _ hi,?_⟩
  rw [d.size,targetSize]
  exact (Nat.mul_le_mul_right _ bound).trans_eq (by ring)

#print axioms selected_rate
end PathDiscrepancy.Grid.Dyadic.Net
