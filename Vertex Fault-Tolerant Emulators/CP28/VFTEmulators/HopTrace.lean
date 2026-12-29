import VFTEmulators.HopGraph
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

variable {x y : Pt} {S : Finset Pt} {n : ℕ}
theorem hitsLine (t : Trace (leg G H) x y n S) (safe : z ∉ S) (i : Pt)
    (lo : chain x ≤ chain i) (hi : chain i ≤ chain y) : i ∈ S := by
  have inj : ∀ m j, chain m = chain j → m = j := by decide
  induction t with
  | nil x => exact mem_singleton.mpr (inj _ _ (le_antisymm hi lo))
  | @cons a₀ b₀ _ _ _ A B e _ ih =>
    obtain ⟨ax,bx,_⟩ := hop_info e.2
    by_cases eq : chain a₀ = chain i
    · rw [← inj _ _ eq];exact mem_union_left _ ax
    have ne : a₀ ≠ z := fun h1 => safe (h1 ▸ mem_union_left _ ax)
    have nf : b₀ ≠ z := fun h1 => safe (h1 ▸ mem_union_left _ bx)
    have := consecutive _ _ ne nf e.1.2
    exact mem_union_right _ (ih (fun h1 => safe (mem_union_right _ h1)) (by omega) hi)
theorem fullLine (t : Trace (leg G H) u v n S) (safe : z ∉ S) :
    ({u,a,b,c,h,v} : Finset Pt) ⊆ S := by
  intro i hi
  apply hitsLine t safe
  · exact Nat.zero_le _
  cases i <;> first | decide | exact False.elim (by simp at hi)

theorem firstStep (g : cost G H unitW ∅ u v ≤ 2) (ok : shortest G H u v ∅ 5 S) :
    ∅ ∪ interior S u v = ({z} : Finset Pt) := by
  obtain ⟨m,eq,_,p,_⟩ := ok
  have sz : S.card ≤ 3 := (leg_info p).2.2.trans (Nat.add_le_add_right
    (show m ≤ 2 by rw [eq] at g;exact_mod_cast g) 1)
  have hz : z ∈ S := by
    by_contra bad
    have h1 := (card_le_card (fullLine p bad)).trans sz
    exact (by decide : ¬ ({u,a,b,c,h,v} : Finset Pt).card ≤ 3) h1
  have a1 : ({u,z,v} : Finset Pt) ⊆ S := by
    simp [insert_subset_iff,hz,(leg_info p).1,(leg_info p).2.1]
  have eq1 := eq_of_subset_of_card_le a1 (sz.trans (by decide))
  rw [← eq1];decide
theorem secondStep (ok : shortest G H u v {z} 5 S) :
    4 < (({z} : Finset Pt) ∪ interior S u v).card := by
  obtain ⟨_,_,_,p,free⟩ := ok
  have sub := fullLine p (disjoint_right.mp free (mem_singleton_self _))
  have q : ({z,a,b,c,h} : Finset Pt) ⊆ {z} ∪ interior S u v := by
    apply Subset.trans _ (union_subset_union (Subset.refl ({z} : Finset Pt))
      (sdiff_subset_sdiff sub (Subset.refl ({u,v} : Finset Pt))))
    decide
  exact lt_of_lt_of_le (by decide) (card_le_card q)

end
end VFTEmulators.FullHop
