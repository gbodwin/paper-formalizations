import OnlineReachabilityPreservers.TerminalCutBudget

/-! Trim the support of the copied family to fit both the original
budget and a constant upper bound relative to its own mean. The capacity multiplier can be any positive integer. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open Finset TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {n p D H k : ℕ} {V : Type} [Fintype V] [LinearOrder V] {rows : Fin p → List V}

theorem trim {C : ℕ} (hc : 0 < C) (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (dense : n ≤ H) (wide : H/n ≤ D)
    (upper : (∑ i, (rows i).length) ≤ H)
    (cap : ∀ z, (occurrences (fun i => (rows i).toFinset) z).card ≤ D)
    (room : Fintype.card V * D ≤ C * (∑ i, (rows i).length)) :
    ∃ A : Finset V, A.card ≤ n ∧ ∃ kept : Fin p → List A,
      (∀ i, (kept i).Nodup) ∧ HalfBridgeFree (Before kept) k ∧
      (∑ i, (rows i).length) ≤ (2*C) * ∑ i, (kept i).length ∧
      (∑ i, (kept i).length) ≤ ∑ i, (rows i).length ∧
      ∀ v, Fintype.card A * (occurrences (fun i => (kept i).toFinset) v).card ≤
        4 * ∑ i, (rows i).length := by
  have pos := (Nat.div_pos dense hn).trans_le wide
  have big : H ≤ 2*n*D := by
    have w := Nat.lt_mul_div_succ H hn
    rw [mul_add,mul_one] at w
    have := Nat.mul_le_mul_left n wide
    have := Nat.le_mul_of_pos_right n pos
    rw [mul_assoc]
    omega
  have bound : Fintype.card V ≤ (2*C)*n := by
    apply Nat.le_of_mul_le_mul_right _ pos
    exact (room.trans (Nat.mul_le_mul_left C (upper.trans big))).trans_eq (by ring)
  let a := min n (Fintype.card V / C + 1)
  have ha : 0 < a := lt_min hn (Nat.succ_pos _)
  have fit : Fintype.card V ≤ (2*C) * a := by
    unfold a
    rcases le_total n (Fintype.card V / C + 1) with le|le
    · rwa [min_eq_left le]
    rw [min_eq_right le]
    exact (Nat.lt_mul_div_succ (Fintype.card V) hc).le.trans
      (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨A,small,credit⟩ := restrict_weighted (n:=a) rows ss fit (Nat.le_mul_of_pos_left _ (by positivity))
  let kept (i : Fin p) := restrictListPath (rows i) A
  have sub (i) : ((kept i).map Subtype.val).Sublist (rows i) := by
    rw [show kept i = restrictListPath (rows i) A from rfl,restrictListPath_map]
    exact List.filter_sublist
  refine ⟨A,small.trans (min_le_left ..),kept,fun i => restrictListPath_nodup (ss i) A,
    ?_,?_,sum_le_sum (fun i _ => by simpa using (sub i).length_le),?_⟩
  · intro k hk bridge late
    let old := bridge.mapVertices Subtype.val Subtype.val_injective
      (fun i _ _ step => listBefore_of_sublist (ss i) (sub i)
        (listBefore_map Subtype.val ((sub i).nodup (ss i)) step))
    exact free hk old late
  · apply Nat.le_of_mul_le_mul_left _ ha
    exact credit.trans_eq (by unfold kept; ring)
  intro v
  have same : occurrences (fun i => (kept i).toFinset) v =
      occurrences (fun i => (rows i).toFinset) v.val := by
    ext i
    simp only [kept,mem_occurrences,List.mem_toFinset,mem_restrictListPath]
  rw [same,Fintype.card_coe]
  let d := (occurrences (fun i => (rows i).toFinset) v.val).card
  have single : d ≤ ∑ i, (rows i).length := by
    have vol := sum_occurrences (fun i => (rows i).toFinset)
    simp only [List.toFinset_card_of_nodup (ss _)] at vol
    rw [← vol]
    exact single_le_sum (f:=fun z => (occurrences (fun i => (rows i).toFinset) z).card)
      (fun _ _ => Nat.zero_le _) (mem_univ v.val)
  have scale : Fintype.card V / C * d ≤ ∑ i, (rows i).length := by
    apply Nat.le_of_mul_le_mul_left _ (hc)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_div_le _ _) (cap _)).trans room
  refine (Nat.mul_le_mul_right d (small.trans (min_le_right ..))).trans ?_
  rw [add_mul,one_mul]
  omega

end OnlineReachabilityPreservers.RankMesh
