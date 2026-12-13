import OnlineReachabilityPreservers.TerminalCutPack
import OnlineReachabilityPreservers.HalfSixAlignedVertexSlice

/-! Budget the copies and record the entire cost of the sublist reductions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalCut
open Detour Finset HalfCrossing
local notation "Before" => SourceAudit.BeforeIn
variable {p n k K D h t c : ℕ}

theorem restrict_weighted {V : Type*} [Fintype V] [LinearOrder V]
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

/-- The output projects to ordered sublists and already fits both budgets.
Only a maximum degree is imposed. -/
def Budgeted (rows : Fin p → List (Fin n)) (k D C : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  ∃ (size : Fin n → ℕ) (A : Finset (Σₗ v : Fin n, Fin (size v))) (out : Fin p → List A),
    A.card ≤ n ∧ (∀ i, ((out i).map (fun z => z.val.fst)).Sublist (rows i)) ∧
    (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧ Unique out ∧
    (∀ z, (occurrences (fun i => (out i).toFinset) z).card ≤ D) ∧
    n * M ≤ C * (n + 2 * (M / D)) * (∑ i, (out i).length)

/-- Keep a core with no cycles on up to h+1 rows. Extra room in the
input cutoff pays for entrances longer than three comparisons. -/
theorem budgeted {rows core : Fin p → List (Fin n)} (ss : ∀ i, (rows i).Nodup)
    (inside : ∀ i, (core i).Sublist (rows i))
    (mass : (∑ i, (rows i).length) ≤ c * ∑ i, (core i).length)
    (free : HalfBridgeFree (Before rows) K) (safe : NoCycle core h)
    (range : k ≤ 2*h+6) (fit : k ≤ h+t+4) (base : k ≤ K) (budget : t+k ≤ K+2)
    (two : 2 ≤ K) (good : 0 < h) (pos : 0 < D) :
    Budgeted rows k D (c * (4*(t+1)) * 5) := by
  let M := ∑ i, (rows i).length
  have simple (i) := (inside i).nodup (ss i)
  have valid : HalfBridgeFree (Before core) K :=
    localOrderAdmissible_of_sublist (half := true) (k := K)
      (paths := rows) (kept := core) ss inside free
  obtain ⟨kept,nested,retained,cut⟩ := reserve core simple t
  obtain ⟨size,copies,proj,nd,ok,unique,cap,lower,upper⟩ :=
    pack simple nested valid cut safe range fit base budget (unique_of_noCycle safe good valid two) pos
  have project (i) := (proj i).trans ((nested i).trans (inside i))
  have le : (∑ i, (kept i).length) ≤ M :=
    sum_le_sum fun i _ => ((nested i).trans (inside i)).length_le
  have total : M ≤ c * (4*(t+1)) * 5 * ∑ i, (copies i).length := by
    rw [mul_assoc,mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ (retained.trans (Nat.mul_le_mul_left _ lower)))
  let W := (Σₗ v : Fin n, Fin (size v))
  have room : Fintype.card W ≤ n + 2 * (M / D) := by
    refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.div_le_div_right le)) n)
    simpa only [W,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using upper
  obtain ⟨A,count,h⟩ := restrict_weighted copies nd room (Nat.le_add_right n _)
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
  · refine (Nat.mul_le_mul_left n total).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_comm n (c * (4*(t+1)) * 5),Nat.mul_assoc,
      Nat.mul_assoc (c * (4*(t+1)) * 5) (n + 2 * (M / D))]
    exact Nat.mul_le_mul_left _ h

end OnlineReachabilityPreservers.TerminalCut
