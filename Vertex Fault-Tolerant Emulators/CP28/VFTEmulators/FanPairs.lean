import VFTEmulators.FanEnds
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def clash (q e : Coin (N m p)) := early J e ∧ ∃ i j, link q = s(x i,y j) ∧ x i ∈ link e
def pairs (p : ℕ) := (cross J p ×ˢ potential J p).filter fun g => clash J g.1 g.2
theorem different (g : Coin (N m p) × Coin (N m p)) (h : g ∈ pairs J p) : g.1 ≠ g.2 := by
  obtain ⟨l,e,_⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_filter.mp (mem_product.mp l).1
  intro eq
  exact ((limits J a).2.2 b).2 (eq.symm ▸ e)
theorem partner {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5)) (q : Coin (N m p)) :
    ∑ g ∈ (potential J p).filter (clash J q), slots s g ≤ 22000*s^82 := by
  by_cases e : ∃ i j, link q = s(x i,y j)
  · obtain ⟨i,j,e⟩ := e
    have sub : (potential J p).filter (clash J q) ⊆ fixed J p i true ∪ fixed J p i false := by
      intro g h
      obtain ⟨a,_,l,k,b,c⟩ := mem_filter.mp h
      have z : i = l := by
        have h := e.symm.trans b
        simp at h
        exact h.1
      subst l
      rcases Sym2.mem_iff.mp c with v1|v1
      · exact mem_union_left _ (mem_filter.mpr ⟨a,v1.symm⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨a,v1.symm⟩)
    apply (sum_le_sum_of_subset sub).trans
    apply le_trans (le_add_self (a := _) (b := ∑ g ∈ fixed J p i true ∩ fixed J p i false, slots s g))
    rw [add_comm,sum_union_inter]
    exact (Nat.add_le_add (fixedSum J hs eq cap i true) (fixedSum J hs eq cap i false)).trans_eq (by ring)
  have empty : (potential J p).filter (clash J q) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro g h
    obtain ⟨_,_,i,j,l,_⟩ := mem_filter.mp h
    exact e ⟨i,j,l⟩
  rw [empty,sum_empty];omega
theorem pairSum {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5)) :
    ∑ g ∈ pairs J p, slots s g.1 * slots s g.2 ≤ 242000000*s^167 := by
  rw [pairs,sum_filter,sum_product]
  apply le_trans (b := (∑ q ∈ cross J p, slots s q) * (22000*s^82))
  · rw [sum_mul]
    apply sum_le_sum
    intro q _
    apply le_trans _ (Nat.mul_le_mul_left _ (partner J hs eq cap q))
    rw [sum_filter,mul_sum]
    apply sum_le_sum
    intro g _
    dsimp only
    split_ifs <;> simp
  exact (Nat.mul_le_mul_right _ (crossSum J hs eq cap)).trans_eq (by ring)

end
end VFTEmulators.Gadget
