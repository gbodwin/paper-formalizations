import OnlineReachabilityPreservers.PeakPhase

/-! Average over one common offset for all rows, after discarding
at most two incidences at each vertex. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {W : ℕ}

def lost (rows : Fin p → List (Fin n)) (r : Fin W) (i : Fin p) :=
  (rows i).toFinset.filter fun z => crosses rows r i z

theorem charge (nd : ∀ i, (rows i).Nodup) (pos : 0 < W) :
    (∑ r : Fin W, ∑ i, (lost rows r i).card) ≤
      2*n*W + (∑ i, (rows i).length) + ∑ z, residual (span rows z) univ := by
  let fee (z : Fin n) (i : Fin p) := (univ.filter fun r : Fin W =>
    z ∈ (rows i).toFinset ∧ crosses rows r i z).card
  let wt (z : Fin n) (i : Fin p) := if z ∈ (rows i).toFinset then 1 else 0
  have total (z) : ∑ i, fee z i ≤ 2*W + ∑ i, wt z i + residual (span rows z) univ := by
    obtain ⟨f,_,few,h⟩ := remove (span rows z) univ
    have heavy : ∑ i ∈ f, fee z i ≤ 2*W := by
      calc
        _ ≤ ∑ _i ∈ f, W := sum_le_sum fun i _ => (card_le_univ _).trans_eq (Fintype.card_fin W)
        _ = f.card*W := by simp
        _ ≤ _ := Nat.mul_le_mul_right W few
    have tail : ∑ i ∈ univ \ f, fee z i ≤ ∑ i, wt z i + residual (span rows z) univ := by
      rw [← h]
      refine le_trans ?_ (Nat.add_le_add_right
        (sum_le_sum_of_subset (subset_univ (univ \ f)) (f := wt z)) _)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases yes : z ∈ (rows i).toFinset
      · rw [show wt z i = 1 from by simp only [wt,yes,ite_true],add_comm]
        refine le_trans ?_ (phases rows pos i z)
        exact card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.2⟩
      have h : z ∉ rows i := fun h => yes (List.mem_toFinset.mpr h)
      simp [fee,h]
    rw [← sum_add_sum_compl f (fee z)]
    exact (Nat.add_le_add heavy tail).trans_eq (add_assoc ..).symm
  have H := sum_le_sum (s := univ) fun z _ => total z
  have all : (∑ z, ∑ i, wt z i) = ∑ i, (rows i).length := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [wt,← card_filter,filter_mem_eq_inter,univ_inter,List.toFinset_card_of_nodup (nd i)]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,all,
    show n*(2*W) = 2*n*W by ring] at H
  refine le_trans (le_of_eq ?_) H
  simp only [lost,fee,card_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  rw [← sum_filter_of_ne (p := fun z => z ∈ (rows i).toFinset) (s := univ)
    (f := fun z => ∑ r : Fin W, if z ∈ (rows i).toFinset ∧ crosses rows r i z then 1 else 0)
    (by intro z _ h;by_contra bad;simp [bad] at h)]
  simp only [filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun z hz => by simp [hz]

end OnlineReachabilityPreservers.PeakCount
