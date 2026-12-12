import OnlineReachabilityPreservers.RavelResistant

/-! Uniform retention unless more than half of the mass can repeatedly
supply disjoint matching certificates. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
variable {n p D r t : ℕ}

def Ravel.bundleLoss (D r t : ℕ) := Ravel.sharedLoss (2*t*(4*Ravel.guards D r)) D

theorem regularization_list_output_average_half_six_of_bundles
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ Ravel.total rows) (long : p ≤ Ravel.total rows)
    (pos : 0 < r) (rounds : 0 < t)
    (thin : 2*Ravel.total (Ravel.resistant rows D r t) ≤ Ravel.total rows) :
    let M := Ravel.total rows
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ Ravel.bundleLoss D r t*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨j,_,batch⟩ := Ravel.resistant_batch ss rounds thin
  exact regularization_list_output_average_half_six_of_local_cuts rows ss free hn hp dense long
    (Ravel.resistant rows D r j) (Ravel.resistant_sub rows D r j) Prod.fst
    (by unfold Ravel.guards; positivity : 0 < Ravel.guards D r) batch

theorem regularization_literal_output_average_half_six_of_bundles
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ Ravel.total rows)
    (pos : 0 < r) (rounds : 0 < t)
    (thin : 2*Ravel.total (Ravel.resistant rows D r t) ≤ Ravel.total rows) :
    let M := Ravel.total rows
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v), Function.Injective clean ∧
      (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*Ravel.bundleLoss D r t)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨j,_,batch⟩ := Ravel.resistant_batch (fun i => (valid i).2) rounds thin
  exact regularization_literal_output_average_half_six_of_local_cuts rows distinct valid free hn hp dense
    (Ravel.resistant rows D r j) (Ravel.resistant_sub rows D r j) Prod.fst
    (by unfold Ravel.guards; positivity : 0 < Ravel.guards D r) batch

end OnlineReachabilityPreservers
