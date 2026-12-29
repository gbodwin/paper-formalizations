import GreedyShortcuts.PackedChainCover

/-! Maximizing the number of covered vertices among a prescribed number of
disjoint chains gives the uncovered-path guarantee. This statement exposes
the combinatorial postcondition needed from a fast flow-based cover routine. -/
namespace GreedyShortcuts.ChainCover

open Finset SimpleGraph DirectedPaths ChainUnion
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {G : V → V → Prop}

def coveredVertices (C : I → Chain G) : Finset V :=
  (Finset.univ : Finset I).biUnion (fun c => (C c).support)

theorem uncovered_bound_of_optimal (C : I → Chain G)
    (hI : Nonempty I) (hdisj : Pairwise (fun i j => Disjoint (C i).support (C j).support))
    (hmax : ∀ D : I → Chain G, Pairwise (fun i j => Disjoint (D i).support (D j).support) →
      (∑ i,(D i).length) ≤ ∑ i,(C i).length)
    {s t : V} (p : DWalk s t) (hp : Allowed G p) (hpath : p.IsPath) :
    (p.support.toFinset \ coveredVertices C).card ≤ Fintype.card V / Fintype.card I := by
  classical
  have hne : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty_iff.mpr hI
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset I) (fun c => (C c).length) hne
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr hI
  have hsmall : (C i).length ≤ Fintype.card V / Fintype.card I := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    have hh := Finset.sum_le_sum (f:=fun _ => (C i).length) hmin
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.mul_comm] at hh
    exact hh.trans (disjoint_length_sum C hdisj)
  by_contra h
  let S := (coveredVertices C)ᶜ
  let r := (p.support.toFinset \ coveredVertices C).card
  have hr : r ≤ (p.support.toFinset ∩ S).card := by
    apply Finset.card_le_card
    intro x hx
    simpa only [S,Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff] using hx
  obtain ⟨c,hc⟩ := UniformChainPacking.extract_chain p hp hpath S r hr
  have hfresh (j : I) : Disjoint c.chain.support (C j).support := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_compl.mp (hc hx)) (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx'⟩)
  let D := Function.update C i c.chain
  have hnew : Pairwise (fun j k => Disjoint (D j).support (D k).support) := by
    intro j k hne
    by_cases hj : j=i
    · subst j
      simpa only [D,Function.update_self,Function.update_of_ne (Ne.symm hne)] using hfresh k
    by_cases hk : k=i
    · subst k
      simpa only [D,Function.update_self,Function.update_of_ne hne] using (hfresh j).symm
    · simpa only [D,Function.update_of_ne hj,Function.update_of_ne hk] using hdisj hne
  have hcard := hmax D hnew
  have hrest : ∑ j ∈ (Finset.univ : Finset I).erase i,(D j).length =
      ∑ j ∈ (Finset.univ : Finset I).erase i,(C j).length := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show D j = C j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [← Finset.sum_erase_add _ (fun j => (D j).length) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (C j).length) (Finset.mem_univ i),hrest] at hcard
  rw [show (D i).length = r from congrArg Chain.length (Function.update_self i c.chain C)] at hcard
  change ¬ r ≤ Fintype.card V / Fintype.card I at h
  omega

end GreedyShortcuts.ChainCover
