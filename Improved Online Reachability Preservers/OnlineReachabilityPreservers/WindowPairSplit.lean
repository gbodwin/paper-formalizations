import OnlineReachabilityPreservers.TerminalNineSplit

/-! The path budget is tested against n, while the degree bound
uses the actual number of available copies. These can differ after
the two-rank selection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open TerminalNine Finset AllCrossings Detour
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M : ℕ} {V : Type} [LinearOrder V] [Fintype V] {rows : Fin p → List V}

theorem fit_actual (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (hp : 0 < p) (large : 2 ≤ h) (fit : Fintype.card V ≤ n)
    (high : Range n p h (∑ i, (rows i).length) p)
    (mass : (∑ i, (rows i).length) ≤ M)
    (degree : ∀ v, Fintype.card V * (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M) :
    ∃ q ≤ p, ∃ out : Fin q → List (Fin (Fintype.card V)), (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) (h+4) ∧
      (∑ i, (rows i).length) ≤ 3 * ∑ j, (out j).length ∧
      (∑ j, (out j).length) ≤ M ∧
      (∀ j, q * (out j).length ≤ 4*M) ∧
      ∀ z, Fintype.card V * (occurrences (fun i => (out i).toFinset) z).card ≤ 4*M := by
  let H := ∑ i, (rows i).length
  let W := 4*H/p
  have count : (eligible rows W).card ≤ p := by
    simpa only [Fintype.card_fin] using card_le_univ (eligible rows W)
  have range : Range n p h H (eligible rows W).card := by
    refine Range.of_size (by omega) high.large ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)).trans high.power
  have wide : 8*p ≤ H := range.wide
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have fitW : H ≤ 2*p*W := by
    have t := Nat.lt_mul_div_succ (4*H) hp
    rw [mul_add,mul_one] at t
    rw [mul_assoc]
    unfold W
    omega
  obtain ⟨dense,power⟩ := range.adjust (show Fintype.card V ≤ 2*n by omega)
  obtain ⟨kept,sub,ok,_,paid⟩ := split_loss ss large free hp pos fitW dense power
  have room : Fintype.card (ListBlockIndex rows W) ≤ 2*p := by
    have b := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at b
    have small : 31*(H/W) ≤ 8*p := Splice.room hp (by omega)
    exact b.trans (by change p + H/W ≤ 2*p; omega)
  have nd (i) := (sub i).nodup (List.filter_sublist.nodup (ss i.fst))
  have cap (v) : Fintype.card V * (occurrences (fun i => (kept i).toFinset) v).card ≤ 4*M := by
    refine (Nat.mul_le_mul_left _ ((card_le_card ?_).trans (splitListPaths_degree rows W v))).trans (degree v)
    intro j hit
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit))))
  have len (i) : p * (kept i).length ≤ 4*M := by
    refine (Nat.mul_le_mul_left p ((sub i).length_le.trans
      (localPathBlock_length _ (ss i.fst) pos _))).trans ?_
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left 4 mass)
  have upper : (∑ i, (kept i).length) ≤ M :=
    (sum_le_sum fun i _ => (sub i).length_le).trans ((splitListPaths_size rows ss W).trans_le mass)
  obtain ⟨q,hq,out,simple,valid,lower,le,short,top⟩ := take_slots nd ok hp room len cap
  exact ⟨q,hq,out,simple,valid,by omega,le.trans upper,short,top⟩

end OnlineReachabilityPreservers.WindowPair
