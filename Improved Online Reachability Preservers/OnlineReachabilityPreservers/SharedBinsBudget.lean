import OnlineReachabilityPreservers.SharedBinsOverlap
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! All copies in a bridge share the same two colors. Count only active
copies, then peel at the original averages without changing either budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {n p r q k M : ℕ} {half : Bool}
  {V : Finset (Fin n)} {I : Finset (Fin p)}

theorem room {U A : Type*} [Fintype U] [Fintype A] [DecidableEq A] (S : Finset U)
    (sets : U → Finset A) (off : ∀ i, i ∉ S → sets i = ∅) :
    (∑ i, (sets i).card) ≤ S.card * Fintype.card A := by
  classical
  rw [← sum_subset (subset_univ S) (f := fun i => (sets i).card)
    (fun i _ m => by rw [off i m,card_empty])]
  exact (sum_le_sum fun i _ => card_le_univ (sets i)).trans_eq (by simp)

def Result (half : Bool) (n p k M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
    (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
    M ≤ 10*mass out ∧ mass out ≤ M ∧ frozenListCaps n p M out

theorem budget (cut : Fin p → List (Fin n)) (ss : ∀ i, (cut i).Nodup)
    (legal : localOrderAdmissible half k cut) (f : Fin p → Fin r) (g : Fin n → Fin q)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vRoom : V.card*r ≤ n) (iRoom : I.card*q ≤ p)
    (off : ∀ v, v ∉ V → hits cut v = ∅) (none : ∀ i, i ∉ I → marks cut i = ∅)
    (degree : ∀ v a, load (hits cut v) f a ≤ 4*M/n)
    (len : ∀ i b, load (marks cut i) g b ≤ 4*M/p)
    (share : 3*M ≤ 5*mass cut) (cap : mass cut ≤ M) : Result half n p k M := by
  let pieces := partitionListIncidences cut f g
  have nd := partitionListIncidences_simple cut f g ss
  have valid := partitionListIncidences_admissible cut f g ss legal
  have vertices : (activeListVertices pieces).card ≤ n := by
    rw [partition_activeVertices_card]
    refine (room V _ ?_).trans ((Nat.mul_le_mul_left _ (Fintype.card_fin r).le).trans vRoom)
    intro v m
    change (hits cut v).image f = ∅
    rw [off v m,image_empty]
  have families : (activeListIndices pieces).card ≤ p := by
    rw [partition_activeIndices_card]
    refine (room I _ ?_).trans ((Nat.mul_le_mul_left _ (Fintype.card_fin q).le).trans iRoom)
    intro i m
    change (marks cut i).image g = ∅
    rw [none i m,image_empty]
  have total : (∑ i, (activeListPaths pieces i).length) = mass cut :=
    (activeListPaths_mass pieces nd).trans (partitionListIncidences_mass cut f g ss)
  apply regularization_list_frozen_after_caps_with_ratios_of_mass
    (vNum := 1) (vDen := 1) (pNum := 1) (pDen := 1) (retention := 10)
    (activeListPaths pieces) (activeListPaths_simple pieces nd)
    (activeListPaths_admissible pieces nd valid) hn hp dense long
    (by decide) (by decide) le_rfl le_rfl
  · simpa only [Fintype.card_coe,one_mul] using vertices
  · simpa only [Fintype.card_coe,one_mul] using families
  · intro j
    rw [activeListPaths_length _ nd,partitionListIncidences_length]
    let i := (ofLex j.val).1
    let b := (ofLex j.val).2
    have eq : (partitionListPaths cut g j.val).toFinset = (marks cut i).filter fun v => g v = b := by
      ext x
      simp [partitionListPaths,marks,i,b]
    have simple : (partitionListPaths cut g j.val).Nodup := List.filter_sublist.nodup (ss i)
    rw [← List.toFinset_card_of_nodup simple,eq]
    exact len i b
  · intro v
    refine (activeListPaths_degree_le pieces v).trans ?_
    rw [partitionListIncidences_degree]
    exact degree _ _
  · exact total.trans_le cap
  rw [total]
  omega

end OnlineReachabilityPreservers.SharedBins
