import Assembly

/-! The sorted packing attains the maximum used in Notes.packing. -/
namespace Balanced
open Notes Finset
variable {α : Type} [LinearOrder α]
variable {P Q : Parts α} {d : ℕ}

/-- Each parent contains at most its quotient in pairwise disjoint d-blocks. -/
theorem local_capacity (U : Finset α) (hd : 0 < d) (hq : Separated Q)
    (hu : Uniform Q d) : (Q.filter fun W => W ⊆ U).card ≤ U.card / d := by
  let R := Q.filter fun W => W ⊆ U
  have hs : Separated R := by
    intro W hw T ht hne
    exact hq (mem_filter.mp hw).1 (mem_filter.mp ht).1 hne
  have hb : R.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨W,hw,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hw).2 hx
  have hc : (R.biUnion id).card = R.card*d := by
    rw [card_biUnion hs,sum_congr rfl (show ∀ W ∈ R, (id W).card = d from
      fun W hw => hu W (mem_filter.mp hw).1)]
    simp
  apply (Nat.le_div_iff_mul_le hd).mpr
  exact hc.symm.le.trans (card_le_card hb)

/-- Even a differently ordered refinement cannot produce more full parts. -/
theorem optimal_card (hp : Partition P) (hd : 0 < d) (hq : Separated Q)
    (hu : Uniform Q d) (hr : Refines Q P) : Q.card ≤ (pack d P).card := by
  let R (U : Finset α) := Q.filter fun W => W ⊆ U
  have he : Q = P.biUnion R := by
    ext W
    constructor
    · intro hw
      obtain ⟨U,hm,hs⟩ := hr W hw
      exact mem_biUnion.mpr ⟨U,hm,mem_filter.mpr ⟨hw,hs⟩⟩
    · intro hw
      obtain ⟨_,_,hs⟩ := mem_biUnion.mp hw
      exact (mem_filter.mp hs).1
  rw [he,(pack_spec hd hp).2.2.2]
  exact card_biUnion_le.trans (sum_le_sum fun U _ => local_capacity U hd hq hu)

variable [Fintype α]

/-- Fixed-size optimality concerns the parent partition, not arbitrary graph partitions. -/
theorem optimal_exception (hp : Partition P) (hd : 0 < d) (hq : Separated Q)
    (hu : Uniform Q d) (hr : Refines Q P) :
    (spare d P).card ≤ (leftover Q).card := by
  have h := (assembled hd hp).balance
  simp only [assemble] at h
  have hb := count_uniform Q hq hu
  have hk := Nat.mul_le_mul_right d (optimal_card hp hd hq hu hr)
  omega

theorem maximal_packing (hp : Partition P) (hd : 0 < d) :
    let R := pack d P
    Proper R ∧ Uniform R d ∧ Refines R P ∧
    (∀ U ∈ P, (U ∩ leftover R).card < d) ∧
    ∀ T, Proper T → Uniform T d → Refines T P →
      T.card ≤ R.card ∧ (leftover R).card ≤ (leftover T).card := by
  obtain ⟨hr,hu,href,_⟩ := pack_spec hd hp
  refine ⟨hr,hu,href,?_,?_⟩
  · intro U hm
    have he : U ∩ leftover (pack d P) = tailSet d U := by
      ext x
      rw [mem_inter]
      exact local_left hd hp hm x
    rw [he,tail_card]
    exact Nat.mod_lt _ hd
  · intro T ht htu htr
    exact ⟨optimal_card hp hd ht.1 htu htr,
      by rw [← spare_eq hd hp]; exact optimal_exception hp hd ht.1 htu htr⟩
end Balanced
