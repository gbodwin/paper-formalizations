import Spanning.PairSides
import Spanning.CloudRegular

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s h k : ℕ}
    {a b : PortPair V s}

theorem law_live (size : Fintype.card V = 2*h) (hp : 0 < h)
    (odd : h*(s*s) = 2*k+1) (diff : a.1 ≠ b.1) (i : Bool) :
    (law a b h i).Nonempty := by
  have sub : ({a.1} : Finset V) ⊆ univ.erase b.1 :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨diff,mem_univ _⟩)
  have t : h ≤ ((univ : Finset V).erase b.1).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,size]
    omega
  obtain ⟨U,x,y,cu⟩ := exists_subsuperset_card_eq sub (by rw [card_singleton];omega) t
  have ua := singleton_subset_iff.mp x
  have ub : b.1 ∉ U := fun m => (mem_erase.mp (y m)).1 rfl
  let W := univ \ U
  have cw : W.card = h := by
    rw [show W = univ \ U from rfl,card_sdiff_of_subset (subset_univ _),card_univ,size,cu]
    omega
  let L : Finset (PortPair V s) := U ×ˢ univ
  let R : Finset (PortPair V s) := W ×ˢ univ
  have l : L.card = 2*k+1 := by simp [L,cu,odd]
  have r : R.card = 2*k+1 := by simp [R,cw,odd]
  have ha : a ∈ L := mem_product.mpr ⟨ua,mem_univ _⟩
  have hb : b ∈ R := mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ub⟩,mem_univ _⟩
  have sides : ∀ z, z ∈ R ↔ z ∉ L := by simp [R,L,W]
  obtain ⟨f,fa,inv,ne,mono⟩ := pair_sides L R ha hb sides l r
  let M : Matching V s := ⟨f,inv,ne⟩
  have fit (c : V → Bool) : Fits {(a,b)} (⟨c,M⟩ : World V s) := by
    intro u m
    obtain rfl := mem_singleton.mp m
    exact fa
  cases i
  · refine ⟨⟨fun _ => true,M⟩,(in_cloud _ _ _).mpr
      ⟨⟨fun _ => rfl,fun _ _ _ => rfl,?_⟩,fit _⟩⟩
    intro v
    simp [size];omega
  · let c := fun z => decide (z ∈ U)
    refine ⟨⟨c,M⟩,(in_cloud _ _ _).mpr ⟨⟨?_,?_,?_⟩,fit _⟩⟩
    · change c a.1 ≠ c b.1
      simp [c,ua,ub]
    · intro z za zb
      have e := mono z za zb
      simp only [L,mem_product,mem_univ,and_true] at e
      change c z.1 = c (f z).1
      simp [c,e]
    · intro v
      change h ≤ (univ.filter fun z => c z = c v).card
      by_cases m : v ∈ U
      · apply le_trans (le_of_eq cu.symm)
        apply card_le_card
        intro z hz
        exact mem_filter.mpr ⟨mem_univ _,by simp [c,hz,m]⟩
      · apply le_trans (le_of_eq cw.symm)
        apply card_le_card
        intro z hz
        exact mem_filter.mpr ⟨mem_univ _,by simp [c,(mem_sdiff.mp hz).2,m]⟩

end Spanning.Lower.Exposure
