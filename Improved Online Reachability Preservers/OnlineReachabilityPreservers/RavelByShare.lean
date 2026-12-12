import OnlineReachabilityPreservers.RavelShare
import OnlineReachabilityPreservers.RavelByMatching

/-! Uniform retention at output averages for a positive share of sources with bounded matchings. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p C D : ℕ}

def Ravel.sharedLoss (C D : ℕ) := C * Ravel.loss ((4*C+1)*D)

theorem regularization_list_output_average_half_six_of_matching_share
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (many : let M := ∑ i, (rows i).length
            M ≤ C*(Ravel.light rows (M/p) D).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ Ravel.sharedLoss C D*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let kept := Ravel.select rows (M/p) D
  let K := ∑ i, (kept i).length
  obtain ⟨share,upper,budget⟩ := Ravel.share ss hp long many
  by_cases big : max n p ≤ K
  · obtain ⟨nk,pk⟩ := max_le_iff.mp big
    have sub (i) : (kept i).Sublist (rows i) := List.filter_sublist
    have ok : HalfBridgeFree (Before kept) 6 :=
      localOrderAdmissible_of_sublist (half := true) ss sub free
    obtain ⟨v,hv,q,hq,clean,simple,good,lo,hi,caps⟩ :=
      regularization_list_output_average_half_six_of_relay_matching kept
        (fun i => (sub i).nodup (ss i)) ok hn hp nk pk (budget pk)
    refine ⟨v,hv,q,hq,clean,simple,good,?_,hi.trans upper,caps⟩
    rw [Ravel.sharedLoss,mul_assoc]
    exact share.trans (Nat.mul_le_mul_left _ lo)
  have factor : C ≤ Ravel.sharedLoss C D := by
    unfold Ravel.sharedLoss Ravel.loss
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long
    (share.trans (Nat.mul_le_mul factor (le_of_not_ge big)))

theorem regularization_literal_output_average_half_six_of_matching_share
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (many : let M := ∑ i, (rows i).length
            M ≤ C*(Ravel.light rows (M/p) D).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*Ravel.sharedLoss C D)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := Ravel.sharedLoss C D) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_matching_share rows
        (fun i => (valid i).2) free hn hp dense long many)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers
