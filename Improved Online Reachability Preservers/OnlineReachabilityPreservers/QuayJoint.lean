import OnlineReachabilityPreservers.QuayEnds

/-! Three legal families get a single combined inequality. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Quay
open River Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W : ℕ} {rows : Fin p → List (Fin n)}

def cost (rows : Fin p → List (Fin n)) (W : ℕ) :=
  (∑ i, bill (rows i).length W)*W

theorem joint (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    1000*(∑ i, (rows i).length) < 771*M + 68*cost rows (4*M/p) := by
  let W := 4*M/p
  let b (i : Fin p) := blocks (rows i).length W
  have total : cost rows W = (∑ i, (b i - 1 - 1))*W +
      (∑ i, (b i - 1))*W + (∑ i, (b i - 0))*W := by
    unfold cost
    simp only [bill,b,Nat.sub_sub,sum_add_distrib,add_mul,Nat.sub_zero]
  by_cases small : 2*cost rows W ≤ 7*M
  · obtain ⟨A,subA,okA,sizeA,mid⟩ := middle ss meet safe free W
    obtain ⟨K,eq,_,B,subB,okB,sizeB,cross⟩ := Fjord.partition ss meet safe free W
    obtain ⟨C,subC,off,ec⟩ := River.complement rows ss W
    rw [total] at small
    have a := charge ss subA okA hn hp dense long upper fail (fun _ => 1)
      (fun i => b i - 1) mid (by change 2*((∑ i, (b i - 1 - 1))*W) ≤ _;omega)
    have c := charge ss subC (local_split ss (@meet) safe free (.inl off))
      hn hp dense long upper fail (fun _ => 0) b
      (fun i x h => ⟨Nat.zero_le _,place (List.mem_toFinset.mp (subC i h))⟩)
      (by change 2*((∑ i, (b i - 0))*W) ≤ _;omega)
    have d := charge ss subB okB hn hp dense long upper fail (fun _ => 1) b
      (fun i x h => ⟨first (cross i x h),place (List.mem_toFinset.mp (subB i h))⟩)
      (by change 2*((∑ i, (b i - 1))*W) ≤ _;omega)
    rw [sizeA] at a
    rw [sizeB] at d
    rw [ec,eq,total]
    exact lt_of_eq_of_lt (by ring) ((add_lt_add (add_lt_add a d) c).trans_eq (by ring))
  · change _ < _ + 68*cost rows W
    omega

end OnlineReachabilityPreservers.Quay
