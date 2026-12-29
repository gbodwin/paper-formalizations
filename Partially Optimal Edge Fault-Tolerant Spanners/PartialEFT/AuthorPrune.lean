import PartialEFT.Density
namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] {G : Graph V E} {H : Finset E}
  {B : Finset (E × E)} {r f : ℕ}

def load (B : Finset (E × E)) (e : E) :=
  (B.filter (fun z => z.1 = e)).card + (B.filter (fun z => z.2 = e)).card

/-- Delete all edges at or above the initial participation threshold.
Both roles of each pair count. Subsequent deletions only decrease loads. -/
theorem prune_both (strong : G.Strong H B r) (hf : 0 < f) (budget : B.card ≤ H.card*f) :
    ∃ D C, H.card ≤ 2*D.card ∧ G.Strong D C r ∧ C.card ≤ D.card*(4*f) ∧
      (∀ d ∈ D, load C d < 4*f) ∧ Local D C (4*f) := by
  let A := H.filter (fun e => 4*f ≤ load B e)
  let D := H \ A
  let C := B.filter (fun z => z.1 ∈ D ∧ z.2 ∈ D)
  have mass : A.card * (4*f) ≤ 2*B.card := by
    calc
      _ = ∑ _e ∈ A, 4*f := by simp
      _ ≤ ∑ e ∈ A, load B e := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ 2*B.card := by
        unfold load
        rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter B A Prod.fst,
          sum_card_fiberwise_eq_card_filter B A Prod.snd,two_mul]
        exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
  have half : 2*A.card ≤ H.card := by
    apply Nat.le_of_mul_le_mul_right _ hf
    rw [← mul_assoc,mul_comm A.card] at mass
    rw [mul_assoc] at mass ⊢
    omega
  have size : H.card ≤ 2*D.card := by
    have := card_le_card_sdiff_add_card (s := H) (t := A)
    unfold D
    omega
  have limit : ∀ d ∈ D, load C d < 4*f := by
    intro d hd
    obtain ⟨i,j⟩ := mem_sdiff.mp hd
    have bound : load B d < 4*f := lt_of_not_ge fun h => j (mem_filter.mpr ⟨i,h⟩)
    have sub : C ⊆ B := filter_subset _ _
    exact lt_of_le_of_lt (Nat.add_le_add
      (card_le_card (filter_subset_filter _ sub)) (card_le_card (filter_subset_filter _ sub))) bound
  refine ⟨D,C,size,⟨?_,?_⟩,?_,limit,?_⟩
  · intro z hz
    obtain ⟨a,b,c⟩ := mem_filter.mp hz
    exact ⟨b,c,(strong.1 z a).2.2⟩
  · intro e he s t l p w hs len h
    obtain ⟨d,hd,b⟩ := strong.2 e (sdiff_subset he) s t l p w hs len
      (fun x hx => ⟨sdiff_subset (h x hx).1,(h x hx).2⟩)
    exact ⟨d,hd,mem_filter.mpr ⟨b,he,(h d hd).1⟩⟩
  · apply ((card_filter_le _ _).trans budget).trans
    rw [← mul_assoc,mul_comm D.card]
    exact Nat.mul_le_mul_right f (by omega)
  · intro d hd
    exact card_image_le.trans ((Nat.le_add_left _ _).trans (limit d hd).le)
end PartialEFT.Graph
