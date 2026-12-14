import OnlineReachabilityPreservers.SharedBinsBudget
import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin

/-! At both ends charge only the copies available on the chosen supports.
A positive surplus suffices even when these supports are small. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset SharedBins
variable {n p r q k M : ℕ} {half : Bool}
  {V : Finset (Fin n)} {I : Finset (Fin p)}


def fee (n p M d l : ℕ) := ((M-1)/(4*n))*d + ((M-1)/(4*p))*l

def Result (half : Bool) (n p k M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
    (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
    M ≤ 8*mass out ∧ mass out ≤ M ∧ frozenListCaps n p M out

theorem peel (cut : Fin p → List (Fin n)) (ss : ∀ i, (cut i).Nodup)
    (legal : localOrderAdmissible half k cut) (f : Fin p → Fin r) (g : Fin n → Fin q)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vRoom : V.card*r ≤ n) (iRoom : I.card*q ≤ p)
    (off : ∀ v, v ∉ V → hits cut v = ∅) (none : ∀ i, i ∉ I → SharedBins.marks cut i = ∅)
    (degree : ∀ v a, load (hits cut v) f a ≤ 4*M/n)
    (len : ∀ i b, load (SharedBins.marks cut i) g b ≤ 4*M/p)
    (share : fee n p M (V.card*r) (I.card*q) < mass cut) (cap : mass cut ≤ M) : Result half n p k M := by
  let pieces := partitionListIncidences cut f g
  have nd := partitionListIncidences_simple cut f g ss
  have valid := partitionListIncidences_admissible cut f g ss legal
  have vertices : (activeListVertices pieces).card ≤ V.card*r := by
    rw [partition_activeVertices_card]
    refine (room V _ ?_).trans (Nat.mul_le_mul_left _ (Fintype.card_fin r).le)
    intro v m
    change (hits cut v).image f = ∅
    rw [off v m,image_empty]
  have families : (activeListIndices pieces).card ≤ I.card*q := by
    rw [partition_activeIndices_card]
    refine (room I _ ?_).trans (Nat.mul_le_mul_left _ (Fintype.card_fin q).le)
    intro i m
    change (SharedBins.marks cut i).image g = ∅
    rw [none i m,image_empty]
  have total : (∑ i, (activeListPaths pieces i).length) = mass cut :=
    (activeListPaths_mass pieces nd).trans (partitionListIncidences_mass cut f g ss)
  refine regularization_list_frozen_of_positive_rounded_capped_rectangle
    (activeListPaths pieces) (activeListPaths_simple pieces nd)
    (activeListPaths_admissible pieces nd valid) hn hp dense long ?_ ?_ (total.trans_le cap)
    univ univ ?_ ?_ ?_
  · intro j
    rw [activeListPaths_length _ nd,partitionListIncidences_length]
    let i := (ofLex j.val).1
    let b := (ofLex j.val).2
    have eq : (partitionListPaths cut g j.val).toFinset = (SharedBins.marks cut i).filter fun v => g v = b := by
      ext x
      simp [partitionListPaths,SharedBins.marks,i,b]
    have simple : (partitionListPaths cut g j.val).Nodup := List.filter_sublist.nodup (ss i)
    rw [← List.toFinset_card_of_nodup simple,eq]
    exact len i b
  · intro v
    refine (activeListPaths_degree_le pieces v).trans ?_
    rw [partitionListIncidences_degree]
    exact degree _ _
  · simpa only [card_univ,Fintype.card_coe] using vertices.trans vRoom
  · simpa only [card_univ,Fintype.card_coe] using families.trans iRoom
  simp only [card_univ,Fintype.card_coe,inter_univ]
  have size : (∑ j, (activeListPaths pieces j).toFinset.card) = mass cut :=
    (sum_congr rfl fun j _ => List.toFinset_card_of_nodup (activeListPaths_simple pieces nd j)).trans total
  refine lt_of_lt_of_eq ?_ size.symm
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ vertices)
    (Nat.mul_le_mul_left _ families)) share

end OnlineReachabilityPreservers.Sluice
