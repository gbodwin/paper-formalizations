import OnlineReachabilityPreservers.TerminalCutBudget

/-! Shrink a set of copies whose total capacity is bounded by the starting mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Finset TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {n p D H k : ℕ} {V : Type} [Fintype V] [LinearOrder V] {rows : Fin p → List V}

theorem trim (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (dense : n ≤ H) (wide : H/n ≤ D)
    (cap : ∀ z, (occurrences (fun i => (rows i).toFinset) z).card ≤ D)
    (room : Fintype.card V * D ≤ 4 * H) :
    ∃ A : Finset V, A.card ≤ n ∧ ∃ kept : Fin p → List A,
      (∀ i, (kept i).Nodup) ∧ HalfBridgeFree (Before kept) k ∧
      (∑ i, (rows i).length) ≤ 8 * ∑ i, (kept i).length ∧
      (∑ i, (kept i).length) ≤ ∑ i, (rows i).length ∧
      ∀ v, Fintype.card A * (occurrences (fun i => (kept i).toFinset) v).card ≤
        4 * H := by
  have pos := (Nat.div_pos dense hn).trans_le wide
  have big : H ≤ 2*n*D := by
    have w := Nat.lt_mul_div_succ H hn
    rw [mul_add,mul_one] at w
    have := Nat.mul_le_mul_left n wide
    have := Nat.le_mul_of_pos_right n pos
    rw [mul_assoc]
    omega
  have bound : Fintype.card V ≤ 8*n := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    rw [mul_assoc] at big
    omega
  obtain ⟨A,small,credit⟩ := restrict_weighted (n:=n) rows ss bound (by omega)
  let kept (i : Fin p) := restrictListPath (rows i) A
  have sub (i) : ((kept i).map Subtype.val).Sublist (rows i) := by
    rw [show kept i = restrictListPath (rows i) A from rfl,restrictListPath_map]
    exact List.filter_sublist
  refine ⟨A,small,kept,fun i => restrictListPath_nodup (ss i) A,
    ?_,?_,sum_le_sum (fun i _ => by simpa using (sub i).length_le),?_⟩
  · intro k hk bridge late
    let old := bridge.mapVertices Subtype.val Subtype.val_injective
      (fun i _ _ step => listBefore_of_sublist (ss i) (sub i)
        (listBefore_map Subtype.val ((sub i).nodup (ss i)) step))
    exact free hk old late
  · apply Nat.le_of_mul_le_mul_left _ hn
    exact credit.trans_eq (by unfold kept; ring)
  intro v
  have same : occurrences (fun i => (kept i).toFinset) v =
      occurrences (fun i => (rows i).toFinset) v.val := by
    ext i
    simp only [kept,mem_occurrences,List.mem_toFinset,mem_restrictListPath]
  rw [same,Fintype.card_coe]
  exact (Nat.mul_le_mul (by simpa using card_le_univ A) (cap _)).trans room

end OnlineReachabilityPreservers.TerminalSequence
