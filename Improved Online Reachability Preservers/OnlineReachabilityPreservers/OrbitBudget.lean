import OnlineReachabilityPreservers.OrbitChoice

/-! Fit the selected family back into the two original budgets. The
upper bounds still refer to M, the retention estimate to the selected U. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Orbit
open Finset SharedBins
local notation "Before" => SourceAudit.BeforeIn

def Small (n p k M U : ℕ) : Prop :=
  ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
    (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
    U ≤ 20*mass out ∧ mass out ≤ U ∧
    (∀ i, (out i).length ≤ 4*M/p) ∧
    (∀ z, (occurrences (fun i => (out i).toFinset) z).card ≤ 4*M/n)

theorem rectangle {n p k M U : ℕ} {V I : Type*} [Fintype V] [LinearOrder V]
    [Fintype I] [LinearOrder I] (out : I → List V) (simple : ∀ i, (out i).Nodup)
    (free : HalfBridgeFree (Before out) k) (hn : 0 < n) (hp : 0 < p)
    (vr : 50 * Fintype.card V ≤ 63*n) (pr : 50 * Fintype.card I ≤ 63*p)
    (lc : ∀ i, (out i).length ≤ 4*M/p)
    (dc : ∀ v, (occurrences (fun i => (out i).toFinset) v).card ≤ 4*M/n)
    (small : (∑ i, (out i).length) ≤ U)
    (pay : 4*U ≤ 5*(∑ i, (out i).length)) : Small n p k M U := by
  let Z (i : I) := (out i).toFinset
  have size : (∑ i, (Z i).card) = ∑ i, (out i).length :=
    sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  obtain ⟨A,B,a,b,paid,_,_⟩ := balancedRectangle_subsystem Z hn hp (by omega) (by omega)
  let cut := restrictListPaths out A B
  have nd (i : B) : (cut i).Nodup := restrictListPath_nodup (simple i.val) A
  have same : (fun i => (cut i).toFinset) = rectanglePaths Z A B :=
    funext fun i => restrictListPaths_toFinset out A B i
  have length (i : B) : (cut i).length ≤ 4*M/p := by
    rw [show (cut i).length = ((out i.val).toFinset ∩ A).card from
      restrictListPath_length (simple i.val) A]
    exact (card_le_card inter_subset_left).trans ((List.toFinset_card_le _).trans (lc _))
  have count : (∑ i, (cut i).length) = ∑ i, (rectanglePaths Z A B i).card := by
    rw [← same]
    exact sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (nd i)).symm
  obtain ⟨ss,ok,sum,degrees,lengths⟩ :=
    relabelListPathsFin_spec (half := true) (k := k) cut nd (restrictListPaths_halfFree simple free A B)
  refine ⟨_,by simpa using a,_,by simpa using b,_,ss,ok,?_,?_,?_,?_⟩
  · unfold mass
    rw [sum,count]
    rw [size] at paid
    omega
  · unfold mass
    rw [sum,count]
    exact (rectanglePaths_mass_le Z A B).trans (size.trans_le small)
  · exact fun i => (lengths i).trans_le (length _)
  intro v
  rw [degrees]
  erw [same]
  exact (rectanglePaths_degree_le Z A B _).trans (dc _)

end OnlineReachabilityPreservers.Orbit
