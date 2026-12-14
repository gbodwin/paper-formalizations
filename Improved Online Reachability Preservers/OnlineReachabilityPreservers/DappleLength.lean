import OnlineReachabilityPreservers.DappleBands

/-! Capping directly covers the complementary range of length excess. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle SharedBins
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D : ℕ} [NeZero D] {rows : Fin p → List (Fin n)}

theorem cap (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (low : 5*listLengthExcess rows (4*mass rows/p) ≤ 3*mass rows) :
    RowBand.Short n p k (mass rows) (3*D) (12*D) := by
  let L := 4*mass rows/p
  let out i := (rows i).take L
  have part i : (out i).Sublist (rows i) := List.take_sublist ..
  have eq : mass out + listLengthExcess rows L = mass rows := by
    unfold mass listLengthExcess
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [out,List.length_take]
    omega
  have pos : 0 < D := NeZero.pos _
  have keep : mass rows ≤ 3*D*mass out := by
    unfold L at eq
    nlinarith only [eq,low,Nat.mul_le_mul_right (mass out) pos]
  refine ⟨n,le_rfl,p,le_rfl,out,fun i => (part i).nodup (ss i),?_,keep,?_,?_⟩
  · intro r len br earlier
    apply free len (br.mapPaths id Function.injective_id
      (fun i _ _ h => listBefore_of_sublist (ss i) (part i) h))
    exact earlier
  · change mass out ≤ mass rows
    omega
  intro i
  have bound : p*L ≤ 4*mass rows := Nat.mul_div_le _ _
  have len : (out i).length ≤ L := by simp [out]
  change _ ≤ 12*D*mass out
  exact (Nat.mul_le_mul_left p len).trans (bound.trans (by nlinarith only [keep]))

end OnlineReachabilityPreservers.Dapple
