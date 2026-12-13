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

/-- Increasing the width by r divides the number of eligible labels by r.
Only the intermediate upper caps grow. -/
theorem fit_scale {r : ℕ} (hr : 0 < r) (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (hp : 0 < p) (large : 2 ≤ h) (fit : Fintype.card V ≤ n)
    (high : Range n p h (∑ i, (rows i).length) (p/r))
    (mass : (∑ i, (rows i).length) ≤ M)
    (degree : ∀ v, Fintype.card V * (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M) :
    ∃ q ≤ p, ∃ out : Fin q → List (Fin (Fintype.card V)), (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) (h+4) ∧
      (∑ i, (rows i).length) ≤ 3 * ∑ j, (out j).length ∧
      (∑ j, (out j).length) ≤ M ∧
      (∀ j, q * (out j).length ≤ 4*(M*r)) ∧
      ∀ z, Fintype.card V * (occurrences (fun i => (out i).toFinset) z).card ≤ 4*(M*r) := by
  let H := ∑ i, (rows i).length
  let W := 4*(H*r)/p
  have up : H ≤ H*r := Nat.le_mul_of_pos_right _ hr
  have wide : 8*p ≤ H := high.wide
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have fitW : H*r ≤ p*W := by
    have t := Nat.lt_mul_div_succ (4*(H*r)) hp
    rw [mul_add,mul_one] at t
    unfold W
    omega
  have count : (eligible rows W).card ≤ p/r := by
    have few : (eligible rows W).card * W ≤ H := by
      rw [← smul_eq_mul,← sum_const]
      exact (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans
        (sum_le_sum_of_subset (subset_univ _))
    apply (Nat.le_div_iff_mul_le hr).mpr
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ few).trans fitW
  have range : Range n p h H (eligible rows W).card := by
    refine Range.of_size (by omega) high.large ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)).trans high.power
  have fitTotal : H ≤ 2*p*W := by rw [mul_assoc]; omega
  obtain ⟨dense,power⟩ := range.adjust (show Fintype.card V ≤ 2*n by omega)
  obtain ⟨kept,sub,ok,_,paid⟩ := split_loss ss large free hp pos fitTotal dense power
  have room : Fintype.card (ListBlockIndex rows W) ≤ 2*p := by
    have b := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at b
    have small : 31*(H/W) ≤ 8*p :=
      (Nat.mul_le_mul_left 31 (Nat.div_le_div_right up)).trans (Splice.room hp (by omega))
    exact b.trans (by change p + H/W ≤ 2*p; omega)
  have nd (i) := (sub i).nodup (List.filter_sublist.nodup (ss i.fst))
  have cap (v) : Fintype.card V * (occurrences (fun i => (kept i).toFinset) v).card ≤ 4*(M*r) := by
    refine (Nat.mul_le_mul_left _ ((card_le_card ?_).trans (splitListPaths_degree rows W v))).trans ((degree v).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr)))
    intro j hit
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit))))
  have len (i) : p * (kept i).length ≤ 4*(M*r) := by
    refine (Nat.mul_le_mul_left p ((sub i).length_le.trans
      (localPathBlock_length _ (ss i.fst) pos _))).trans ?_
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ mass))
  have upper : (∑ i, (kept i).length) ≤ M :=
    (sum_le_sum fun i _ => (sub i).length_le).trans ((splitListPaths_size rows ss W).trans_le mass)
  obtain ⟨q,hq,out,simple,valid,lower,le,short,top⟩ := take_slots nd ok hp room len cap
  exact ⟨q,hq,out,simple,valid,by omega,le.trans upper,short,top⟩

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
  simpa only [Nat.mul_one,Nat.div_one] using
    fit_scale (r:=1) (by decide) ss free hp large fit (by simpa only [Nat.div_one] using high) mass degree

end OnlineReachabilityPreservers.WindowPair
