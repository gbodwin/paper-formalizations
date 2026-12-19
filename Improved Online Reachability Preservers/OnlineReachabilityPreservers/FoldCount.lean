import OnlineReachabilityPreservers.FoldVolume

/-! An upper bound on the number of crossing positions in the input,
not merely in a subfamily where the returns happen to be disjoint. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p k r W : ℕ} {rows : Fin p → List (Fin n)}

theorem count (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < r) (cost : 2*r+6 ≤ k)
    (width : 0 < W) (room : (∑ i, (rows i).length)/W ≤ 2*p) :
    let N := ∑ i, (Crossing.starts rows W r i).length
    N ≤ 18432*r*max n p ∨ N^6 ≤ (18432*r)^6*(n^4*p^3) := by
  intro N
  obtain ⟨kept,base,sub,share,out⟩ := Crossing.select ss free (by omega) pos W
  unfold Crossing.factor at share
  have external : Outside rows W r (fun i => (kept i).toFinset) := by
    intro i x hx
    obtain ⟨v,a,q,nd,len,on,lt,off⟩ := out _ _ (List.mem_toFinset.mp hx)
    exact ⟨v,a,q,nd,len,on,lt,fun j m => by simp [off j m]⟩
  have bound := blockIndex_card_precise (fun i => (rows i).toFinset) width
  simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
  have slots : Fintype.card (ListBlockIndex rows W) ≤ 3*p :=
    bound.trans ((Nat.add_le_add_left room p).trans_eq (by omega))
  let T i := (kept i).toFinset
  have total : (∑ j, (marked rows W T j).length) = ∑ i, (kept i).length := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (marked rows W T j).length) = _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    have incl : T i ⊆ (rows i).toFinset :=
      fun _ h => List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp h))
    exact (MixedBlock.mass _ (ss i) _ incl W).trans (List.toFinset_card_of_nodup ((sub i).nodup (ss i)))
  have pay := volume ss base cost hn hp slots external (fun i x hx => List.mem_toFinset.mp hx)
  dsimp only at pay
  rw [total] at pay
  rcases le_total (∑ i, (kept i).length) (72*max n p) with small|large
  · exact .inl (share.trans ((Nat.mul_le_mul_left _ small).trans_eq (by ring)))
  right
  refine (Nat.pow_le_pow_left share 6).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (pay large)).trans_eq (by ring)

end OnlineReachabilityPreservers.Fold
