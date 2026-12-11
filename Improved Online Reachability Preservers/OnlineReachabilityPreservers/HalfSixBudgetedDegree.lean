import OnlineReachabilityPreservers.HalfSixTerminalScore
import OnlineReachabilityPreservers.HalfSixAlignedVertexSlice
import OnlineReachabilityPreservers.LocalInducedPaths

/-! Fit the terminal-score construction back into the original vertex budget. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem keep_heaviest_labels {V : Type*} [Fintype V] [LinearOrder V]
    {p n b : ℕ} (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (room : Fintype.card V ≤ b) (large : n ≤ b) :
    ∃ A : Finset V, A.card ≤ n ∧
      n * (∑ i, (rows i).length) ≤ b * (∑ i, (restrictListPath (rows i) A).length) := by
  let w (v : V) := (occurrences (fun i => (rows i).toFinset) v).card
  have total : (∑ v, w v) = ∑ i, (rows i).length := by
    simpa only [w,List.toFinset_card_of_nodup (simple _)] using
      sum_occurrences (fun i => (rows i).toFinset)
  have choose : ∃ A : Finset V, A.card ≤ n ∧ n * (∑ v, w v) ≤ b * ∑ v ∈ A, w v := by
    by_cases fit : n ≤ Fintype.card V
    · obtain ⟨A,count,h⟩ := exists_weighted_support_of_card w fit
      exact ⟨A,count.le,h.trans (Nat.mul_le_mul_right _ room)⟩
    exact ⟨univ,by rw [card_univ]; omega,Nat.mul_le_mul_right _ large⟩
  obtain ⟨A,count,h⟩ := choose
  let cut (i : Fin p) := restrictListPath (rows i) A
  have same (v : A) : occurrences (fun i => (cut i).toFinset) v =
      occurrences (fun i => (rows i).toFinset) v.val := by
    ext i
    simp only [cut,mem_occurrences,List.mem_toFinset,mem_restrictListPath]
  have mass : (∑ i, (cut i).length) = ∑ v ∈ A, w v := by
    have eq := sum_occurrences (fun i => (cut i).toFinset)
    have nd (i : Fin p) : (cut i).Nodup := restrictListPath_nodup (simple i) A
    simp only [same,List.toFinset_card_of_nodup (nd _)] at eq
    exact eq.symm.trans (A.sum_coe_sort w)
  exact ⟨A,count,by rw [total,← mass] at h; exact h⟩

/-- A variable degree cap at fixed row and label budgets. The projection back
to each original row is an ordered sublist, so length bounds are inherited. -/
theorem exists_half_six_budgeted_degree_split {n p D : ℕ} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) (pos : 0 < D) :
    let M := ∑ i, (rows i).length
    ∃ (size : Fin n → ℕ) (A : Finset (Σₗ v : Fin n, Fin (size v))) (out : Fin p → List A),
      A.card ≤ n ∧ (∀ i, ((out i).map (fun z => z.val.fst)).Sublist (rows i)) ∧
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) 6 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ out i → x ∈ out j → y ∈ out i → y ∈ out j → x = y) ∧
      (∀ z, (occurrences (fun i => (out i).toFinset) z).card ≤ D) ∧
      n * (M + (univ.filter fun i => rows i ≠ []).card) ≤
        10 * (n + 2 * (M / D)) * (∑ i, (out i).length) := by
  intro M
  obtain ⟨size,copies,project,nd,ok,unique,cap,lower,upper⟩ :=
    exists_half_six_degree_split rows simple free pos
  let W := (Σₗ v : Fin n, Fin (size v))
  have room : Fintype.card W ≤ n + 2 * (M / D) := by
    simpa only [W,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using upper
  obtain ⟨A,count,h⟩ := keep_heaviest_labels copies nd room (Nat.le_add_right n _)
  let out (i : Fin p) := restrictListPath (copies i) A
  have sub (i : Fin p) : ((out i).map Subtype.val).Sublist (copies i) := by
    rw [show out i = restrictListPath (copies i) A from rfl,restrictListPath_map]
    exact List.filter_sublist
  refine ⟨size,A,out,count,?_,fun i => restrictListPath_nodup (nd i) A,?_,?_,?_,?_⟩
  · intro i
    simpa only [List.map_map,Function.comp_def] using
      ((sub i).map (fun z : W => z.fst)).trans (project i)
  · intro k hk bridge late
    let old := bridge.mapVertices Subtype.val Subtype.val_injective
      (fun i _ _ step => listBefore_of_sublist (nd i) (sub i)
        (listBefore_map Subtype.val ((sub i).nodup (nd i)) step))
    exact ok hk old late
  · intro i j x y ne a b c d
    exact Subtype.ext (unique ne (mem_restrictListPath.mp a) (mem_restrictListPath.mp b)
      (mem_restrictListPath.mp c) (mem_restrictListPath.mp d))
  · intro z
    have same : occurrences (fun i => (out i).toFinset) z =
        occurrences (fun i => (copies i).toFinset) z.val := by
      ext i
      simp only [out,mem_occurrences,List.mem_toFinset,mem_restrictListPath]
    rw [same]
    exact cap _
  · refine (Nat.mul_le_mul_left n lower).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_comm n 10,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 10 h

/-- At the original upper degree threshold, retain three fiftieths of
the mass plus the nonempty-row credit. No row grows. -/
theorem exists_half_six_original_upper_degree {n p : ℕ} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ (size : Fin n → ℕ) (A : Finset (Σₗ v : Fin n, Fin (size v))) (out : Fin p → List A),
      A.card ≤ n ∧ (∀ i, ((out i).map (fun z => z.val.fst)).Sublist (rows i)) ∧
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) 6 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ out i → x ∈ out j → y ∈ out i → y ∈ out j → x = y) ∧
      (∀ z, n * (occurrences (fun i => (out i).toFinset) z).card ≤ 4 * M) ∧
      3 * (M + (univ.filter fun i => rows i ≠ []).card) ≤ 50 * (∑ i, (out i).length) := by
  intro M
  change n ≤ M at dense
  let D := 4 * M / n
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have bottom : 3 * M ≤ n * D := by
    have eq := Nat.mod_add_div (4*M) n
    have small := Nat.mod_lt (4*M) hn
    unfold D
    omega
  have count : 3 * (M / D) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self M D)).trans bottom
  obtain ⟨size,A,out,room,sub,nd,ok,unique,cap,h⟩ :=
    exists_half_six_budgeted_degree_split rows simple free pos
  refine ⟨size,A,out,room,sub,nd,ok,unique,fun z =>
    (Nat.mul_le_mul_left n (cap z)).trans (Nat.mul_div_le (4*M) n),?_⟩
  have factor : 3 * (10 * (n + 2 * (M / D))) ≤ n * 50 := by omega
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc, ← Nat.mul_assoc n 50]
  refine (Nat.mul_le_mul_left 3 h).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ factor

end OnlineReachabilityPreservers
