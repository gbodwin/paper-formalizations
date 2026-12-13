import OnlineReachabilityPreservers.TerminalNineSelection
import OnlineReachabilityPreservers.TerminalNineCopies

/-! The exceptional case entails all four events at almost every
incidence. Here the reference mass always precedes all cuts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Detour Finset TerminalCut
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {p n D r : ℕ} {rows : Fin p → List (Fin n)}

def Sparse (rows : Fin p → List (Fin n)) (r : ℕ) : Prop :=
  (∑ i, (rows i).length) ≤ r * ∑ i, (light rows i).length

theorem budget (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (share : Sparse rows r) (pos : 0 < D) : Budgeted rows 9 D (r * 262144 * 5) := by
  let M := ∑ i, (rows i).length
  obtain ⟨test,kept,nested,bad,cut,safe,retained⟩ := prepare ss free
  have valid : HalfBridgeFree (Before kept) 9 :=
    localOrderAdmissible_of_sublist (half := true) ss nested free
  have one := unique_of_noCycle safe (by decide) valid (by decide)
  obtain ⟨size,copies,proj,nd,ok,unique,cap,lower,upper⟩ :=
    TerminalNine.pack ss nested free bad cut safe one pos
  have project (i) := (proj i).trans (nested i)
  have le : (∑ i, (kept i).length) ≤ M :=
    sum_le_sum fun i _ => (nested i).length_le
  have total : M ≤ r * 262144 * 5 * ∑ i, (copies i).length := by
    rw [mul_assoc,mul_assoc]
    exact Nat.le_trans share (Nat.mul_le_mul_left _ (retained.trans (Nat.mul_le_mul_left _ lower)))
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
    rw [← Nat.mul_assoc,Nat.mul_comm n (r * 262144 * 5),Nat.mul_assoc,
      Nat.mul_assoc (r * 262144 * 5) (n + 2 * (M / D))]
    exact Nat.mul_le_mul_left _ h


theorem degree (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) (share : Sparse rows r) :
    UpperDegree rows 9 (2184534 * r) := by
  apply upper_degree hn dense (fun _ => budget ss free share)
  omega

end OnlineReachabilityPreservers.TerminalNine
