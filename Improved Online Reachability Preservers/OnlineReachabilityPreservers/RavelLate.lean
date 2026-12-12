import OnlineReachabilityPreservers.RavelLayerCost
import OnlineReachabilityPreservers.RavelLayerOutput

/-! Apply the iterative test after removing opposite intersections.
One sufficient condition now uses only the lengths in arrival order. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r D : ℕ}

namespace Ravel

def lateLoss (r D : ℕ) := 2*sharedLoss (2*r) D

/-- A direct upper bound on the mass surviving r rounds whenever
more than a quarter of the original mass remains. -/
theorem late_bound (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (D r : ℕ) :
    let M := total rows
    let H := total (layer (removeOppositeIntersections rows) D r)
    M < 4*H → H ≤ capacity rows D r (M/(4*p)) := by
  intro M H rich
  let a := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have le : M/(4*p) ≤ H/p := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (show M/4 ≤ H by omega)
  have one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ a i → x ∈ a j → y ∈ a i → y ∈ a j → x = y :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique ss free (by decide) ne
  refine (capacity_bound (rows := a) (D := D) (r := r) (fun i => (sub i).nodup (ss i)) one le).trans ?_
  apply sum_le_sum
  intro i _
  split
  · exact Nat.sub_le_sub_right (sub i).length_le _
  exact le_rfl

end Ravel

/-- The second test needs no matching computation, only the ordered input lengths. -/
theorem regularization_list_output_average_half_six_of_late
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (pos : 0 < r)
    (test : let M := Ravel.total rows
            let a := removeOppositeIntersections rows
            2*Ravel.total (Ravel.layer a D r) ≤ Ravel.total a ∨
              4*Ravel.capacity rows D r (M/(4*p)) ≤ M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ Ravel.lateLoss r D*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let a := removeOppositeIntersections rows
  let K := Ravel.total a
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (a i).Nodup := (sub i).nodup (ss i)
  have kept : M ≤ 2*K := removeOppositeIntersections_mass ss free (by decide)
  have upper : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have thin : 2*Ravel.total (Ravel.layer a D r) ≤ K := by
    rcases test with small|lim
    · exact small
    by_contra! big
    change 4*Ravel.capacity rows D r (M/(4*p)) ≤ M at lim
    have below : M < 4*Ravel.total (Ravel.layer a D r) := by omega
    have cap : Ravel.total (Ravel.layer a D r) ≤ Ravel.capacity rows D r (M/(4*p)) :=
      Ravel.late_bound rows ss free D r below
    omega
  by_cases big : max n p ≤ K
  · obtain ⟨nk,pk⟩ := max_le_iff.mp big
    obtain ⟨v,hv,q,hq,out,simple,ok,lo,hi,caps⟩ :=
      regularization_list_output_average_half_six_of_layers a nd
        (removeOppositeIntersections_halfFree ss free) hn hp nk pk pos thin
    refine ⟨v,hv,q,hq,out,simple,ok,?_,hi.trans upper,caps⟩
    rw [Ravel.lateLoss,mul_assoc]
    exact kept.trans (Nat.mul_le_mul_left _ lo)
  have factor : 2 ≤ Ravel.lateLoss r D := by
    unfold Ravel.lateLoss Ravel.sharedLoss Ravel.loss
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long
    (kept.trans (Nat.mul_le_mul factor (le_of_not_ge big)))

theorem regularization_literal_output_average_half_six_of_late
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (pos : 0 < r)
    (test : let M := Ravel.total rows
            let a := removeOppositeIntersections rows
            2*Ravel.total (Ravel.layer a D r) ≤ Ravel.total a ∨
              4*Ravel.capacity rows D r (M/(4*p)) ≤ M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v), Function.Injective clean ∧
      (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*Ravel.lateLoss r D)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := Ravel.lateLoss r D) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_late rows
        (fun i => (valid i).2) free hn hp dense long pos test)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers
