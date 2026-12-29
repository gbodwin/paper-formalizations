import Spanning.BlockSeeds

namespace Spanning.Lower.Exposure
open Finset
variable {X R : Type} [DecidableEq R]

def part (S : Finset X) (f : X → R) (r : R) := S.filter fun x => f x = r
def good (S : Finset X) (f : X → R) (U : Finset R) := S.filter fun x => f x ∈ U
def bad (S : Finset X) (f : X → R) (U : Finset R) := S.filter fun x => f x ∉ U
def yes (S : Finset X) (g : X → Bool) := (S.filter fun x => g x = true).card

theorem split (S : Finset X) (f : X → R) (U : Finset R) :
    (good S f U).card + (bad S f U).card = S.card :=
  card_filter_add_card_filter_not (fun x => f x ∈ U)

theorem part_sum (S : Finset X) (f : X → R) (U : Finset R) (g : X → ℕ) :
    (∑ r ∈ U, ∑ x ∈ part S f r, g x) = ∑ x ∈ good S f U, g x := by
  have h : ∀ x ∈ good S f U, f x ∈ U := fun _ m => (mem_filter.mp m).2
  rw [← sum_fiberwise_of_maps_to h g]
  apply sum_congr rfl
  intro r hr
  have eq : part S f r = (good S f U).filter fun x => f x = r := by
    ext x
    simp only [part,good,mem_filter]
    exact ⟨fun ⟨m,e⟩ => ⟨⟨m,e.symm ▸ hr⟩,e⟩,fun ⟨m,e⟩ => ⟨m.1,e⟩⟩
  rw [eq]

theorem yes_good (S : Finset X) (f : X → R) (U : Finset R) (g : X → Bool) :
    (∑ r ∈ U, yes (part S f r) g) = yes (good S f U) g := by
  simpa only [yes,Spanning.Lower.filter_sum] using
    part_sum S f U (fun x => if g x then 1 else 0)

theorem size_good (S : Finset X) (f : X → R) (U : Finset R) {c : ℕ}
    (h : ∀ r ∈ U, (part S f r).card = c) : (good S f U).card = U.card*c := by
  have e := part_sum S f U (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  rw [← e,sum_congr rfl h,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem yes_split (S : Finset X) (f : X → R) (U : Finset R) (g : X → Bool) :
    yes S g ≤ yes (good S f U) g + (bad S f U).card := by
  classical
  have sub : (S.filter fun x => g x = true) ⊆
      ((good S f U).filter fun x => g x = true) ∪ bad S f U := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    by_cases h : f x ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,h⟩,b⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨a,h⟩)
  exact (card_le_card sub).trans (card_union_le ..)

end Spanning.Lower.Exposure
