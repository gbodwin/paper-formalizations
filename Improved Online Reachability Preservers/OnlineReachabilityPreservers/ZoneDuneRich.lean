import OnlineReachabilityPreservers.ShortFullCore

/-! Keep vertices with at least four incident paths and charge the omitted suffixes once. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
theorem richPart (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) :
    ∃ (H : Finset (Fin n)) (out : Fin p → List (Fin n)),
      (∀ i, (out i).Sublist (rows i)) ∧ (∀ i, ∀ v ∈ out i, v ∈ H) ∧
      BridgeFree (Before out) (h+5) ∧ Rich out 2 ∧
      (∑ i, (rows i).length) ≤ (∑ i, (out i).length) + 3*(n-H.card) := by
  classical
  let H := univ.filter fun v => 4 ≤ (incident rows v).card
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
  have small : (∑ v ∈ univ \ H, (incident rows v).card) ≤ 3*(n-H.card) := by
    have each (v) (m : v ∈ univ \ H) : (incident rows v).card ≤ 3 :=
      Nat.le_of_not_gt fun high => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,high⟩)
    simpa only [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ H),
      card_univ,Fintype.card_fin,mul_comm] using sum_le_sum each
  rw [← total ss,← total nd,← sum_sdiff (subset_univ H)]
  have saved : (∑ v ∈ H, (incident rows v).card) ≤ ∑ v, (incident out v).card := by
    rw [sum_congr rfl (fun v m => congrArg Finset.card (same v m).symm)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => Nat.zero_le _)
  omega

theorem tails (ss : ∀ i, (rows i).Nodup) (H : Finset (Fin n)) (w : ℕ) :
    (∑ v ∈ H, ((incident rows v).card - (wideRows rows w v).card)) ≤ p*w := by
  let T i := (rows i).take ((rows i).length-w)
  have nt i : (T i).Nodup := (ss i).take
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun _ _ _ => Nat.zero_le _)).trans ?_
  have part v : (wideRows rows w v).card ≤ (incident rows v).card :=
    card_le_card fun i m => mem_filter.mpr ⟨mem_univ _,List.mem_of_mem_take (mem_filter.mp m).2⟩
  have eq := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => Nat.sub_add_cancel (part v))
  rw [sum_add_distrib,total ss] at eq
  change _ + (∑ v, (incident T v).card) = _ at eq
  rw [total nt] at eq
  have g i : (rows i).length ≤ (T i).length+w := by
    simp only [T,List.length_take]
    omega
  have le := sum_le_sum (s := univ) (fun i _ => g i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
  omega

end OnlineReachabilityPreservers.Detour.Dune
