import OnlineReachabilityPreservers.RavelLayers

/-! A single large batch of removed occurrences suffices. No multiplicative
penalty is incurred for each round preceding the chosen batch. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r D : ℕ}

theorem regularization_list_output_average_half_six_of_layers
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (pos : 0 < r) (thin : 2*Ravel.total (Ravel.layer rows D r) ≤ Ravel.total rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ Ravel.sharedLoss (2*r) D*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  obtain ⟨j,_,batch⟩ := Ravel.many_light ss D r pos
  let a := Ravel.layer rows D j
  let K := Ravel.total a
  let C := 2*r
  have sub (i) : (a i).Sublist (rows i) := Ravel.layer_sub rows D j i
  have nd (i) := (sub i).nodup (ss i)
  have upper : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have many : M ≤ C*(Ravel.light a (K/p) D).card := by
    change M ≤ Ravel.total (Ravel.layer rows D r) + r*(Ravel.light a (K/p) D).card at batch
    change 2*Ravel.total (Ravel.layer rows D r) ≤ M at thin
    rw [show C = 2*r from rfl,mul_assoc]
    omega
  let kept := Ravel.select a (K/p) D
  let H := Ravel.total kept
  have keepSub (i) : (kept i).Sublist (a i) := List.filter_sublist
  have keepNd (i) := (keepSub i).nodup (nd i)
  have fits : H ≤ K := sum_le_sum fun i _ => (keepSub i).length_le
  have size : (Ravel.light a (K/p) D).card = H := by
    rw [← Ravel.selects]
    exact pieceIncidences_card keepNd univ
  rw [size] at many
  by_cases big : max n p ≤ H
  · obtain ⟨nh,ph⟩ := max_le_iff.mp big
    have ok : HalfBridgeFree (Before kept) 6 :=
      localOrderAdmissible_of_sublist (half := true) ss (fun i => (keepSub i).trans (sub i)) free
    obtain ⟨_,_,budget⟩ := Ravel.share (C := C) (D := D) nd hp (ph.trans fits)
      (upper.trans (show M ≤ C*(Ravel.light a (K/p) D).card by rwa [size]))
    obtain ⟨v,hv,q,hq,clean,simple,good,lo,hi,caps⟩ :=
      regularization_list_output_average_half_six_of_relay_matching kept keepNd ok hn hp nh ph (budget ph)
    refine ⟨v,hv,q,hq,clean,simple,good,?_,hi.trans (fits.trans upper),caps⟩
    rw [Ravel.sharedLoss,mul_assoc]
    exact many.trans (Nat.mul_le_mul_left _ lo)
  have factor : C ≤ Ravel.sharedLoss C D := by
    unfold Ravel.sharedLoss Ravel.loss
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long
    (many.trans (Nat.mul_le_mul factor (le_of_not_ge big)))

theorem regularization_literal_output_average_half_six_of_layers
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (pos : 0 < r) (thin : 2*Ravel.total (Ravel.layer rows D r) ≤ Ravel.total rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v), Function.Injective clean ∧
      (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*Ravel.sharedLoss (2*r) D)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := Ravel.sharedLoss (2*r) D) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_layers rows
        (fun i => (valid i).2) free hn hp dense long pos thin)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers
