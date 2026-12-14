import OnlineReachabilityPreservers.DappleLength

/-! A linear weighted census suffices at the output averages through eight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle SharedBins
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D : ℕ} [NeZero D] {rows : Fin p → List (Fin n)}

def Fits (rows : Fin p → List (Fin n)) (k D : ℕ) :=
  ∃ (cut : longRows rows → List (Fin n)) (T : Type) (_ : Fintype T)
      (F : T → List (Step (longRows rows) (Fin n))) (j l : T → longRows rows) (x : T → Fin n),
    (∀ i, (cut i).Sublist (rows i.val)) ∧ (∀ t, Forest (F t)) ∧
    16 * missing (lengthsOf rows) (4*mass rows/p) cut ≤ mass rows ∧
    20 * Tangle.cost F (fun i => lengthsOf rows i / (4*mass rows/p)) (seeds n p) ≤
      D * seeds n p * mass rows ∧
    Two cut k (Similar (lengthsOf rows)) F j l x ∧ (∀ t, j t ≠ l t)

omit [NeZero D] in
theorem fits (low : 20*Tangle.total rows k ≤ D*seeds n p*mass rows) : Fits rows k D := by
  obtain ⟨l,diff,plan⟩ := certifies (lengthsOf rows) (Tangle.full rows) k
  refine ⟨Tangle.full rows,_,inferInstance,_,_,l,_,fun _ => List.Sublist.refl _,
    fun t => Tangle.simple t,?_,?_,plan,diff⟩
  · have no : missing (lengthsOf rows) (4*mass rows/p) (Tangle.full rows) = 0 :=
      sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (Nat.sub_le _ _)
    rw [no,mul_zero]
    exact Nat.zero_le _
  unfold Tangle.cost
  rw [(returns (lengthsOf rows) (Tangle.full rows) k).sum_coe_sort
    (fun t => seeds n p / factor (fun i => lengthsOf rows i / (4*mass rows/p)) t.2)]
  exact low

theorem short (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hp : 0 < p) (long : 8*p < mass rows) (test : Fits rows k D) :
    RowBand.Short n p k (mass rows) (3*D) (12*D) := by
  by_cases low : 5*listLengthExcess rows (4*mass rows/p) ≤ 3*mass rows
  · exact cap ss free low
  obtain ⟨cut,T,inst,F,j,l,x,sub,forest,loss,lowCost,plan,diff⟩ := test
  have legal : HalfBridgeFree (Before cut) k := by
    intro r len br earlier
    apply free len (br.mapPaths Subtype.val Subtype.val_injective
      (fun i _ _ h => listBefore_of_sublist (paths := fun i : longRows rows => rows i.val)
        (ss i.val) (sub i) h))
    exact earlier
  apply Dapple.bands (fun i => (sub i).nodup (ss i.val)) legal hp long
    (lengthsOf rows) (fun i => (mem_filter.mp i.property).2) (fun i => (sub i).length_le)
    _ _ forest loss lowCost plan diff
  · unfold lengthsOf
    rw [(longRows rows).sum_coe_sort (fun i => (rows i).length)]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Raffle.excess_eq]
  omega

end OnlineReachabilityPreservers.Dapple
