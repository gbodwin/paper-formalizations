import OnlineReachabilityPreservers.ShortFullScale

/-! Discard vertices of degree at most four. Record their number as well
as their mass, since each discarded vertex frees a place in the budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

open Detour.Fork

theorem core (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) :
    ∃ (H : Finset (Fin n)) (out : Fin p → List (Fin n)),
      (∀ i, (out i).Sublist (rows i)) ∧ (∀ i, ∀ v ∈ out i, v ∈ H) ∧
      BridgeFree (Before out) (h+5) ∧ Rich out 3 ∧
      (∑ i, (rows i).length) ≤ (∑ i, (out i).length) + 4*(n-H.card) := by
  classical
  let H := univ.filter fun v => 5 ≤ (incident rows v).card
  let out i := (rows i).filter fun v => decide (v ∈ H)
  have sub (i) : (out i).Sublist (rows i) := List.filter_sublist
  have nd i := (sub i).nodup (ss i)
  have inside i v (m : v ∈ out i) : v ∈ H := of_decide_eq_true (List.mem_filter.mp m).2
  have same (v) (m : v ∈ H) : incident out v = incident rows v := by
    ext i
    simp [incident,out,m]
  refine ⟨H,out,sub,inside,?_,?_,?_⟩
  · intro t size
    exact ⟨fun b => (free size).false (b.mapPaths id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (ss i) (sub i) step))⟩
  · intro i v on
    have m := inside i v on
    rw [same v m]
    exact (mem_filter.mp m).2
  have small : (∑ v ∈ univ \ H, (incident rows v).card) ≤ 4*(n-H.card) := by
    have each (v) (m : v ∈ univ \ H) : (incident rows v).card ≤ 4 :=
      Nat.le_of_not_gt fun high => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,high⟩)
    simpa only [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ H),
      card_univ,Fintype.card_fin,mul_comm] using sum_le_sum each
  rw [← total ss,← total nd,← sum_sdiff (subset_univ H)]
  have saved : (∑ v ∈ H, (incident rows v).card) ≤ ∑ v, (incident out v).card := by
    rw [sum_congr rfl (fun v m => congrArg Finset.card (same v m).symm)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => Nat.zero_le _)
  omega

end OnlineReachabilityPreservers.ShortFull
