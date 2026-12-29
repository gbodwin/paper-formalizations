import Spanning.Records
import Spanning.Oracle
import Mathlib.Data.Finset.Prod

namespace Spanning
open Finset
variable {n : ℕ} {G : Graph (Vertex n)} {c : Vertex n → Vertex n}
  {A : Finset (Vertex n)} {R : Records (Vertex n)}

theorem spoke_count (s : Simple G) (c : Vertex n → Vertex n) :
    (spokes G c).card ≤ n := by
  have sub : spokes G c ⊆ univ.image (fun x => key x (c x)) := by
    intro e he
    obtain ⟨g,h⟩ := mem_filter.mp he
    rcases h with eq|eq
    · exact mem_image.mpr ⟨e.1,mem_univ _,by rw [eq,canonical s g]⟩
    · exact mem_image.mpr ⟨e.2,mem_univ _,by rw [eq,key_swap,canonical s g]⟩
  simpa using (card_le_card sub).trans card_image_le

theorem saved_three (s : Simple G) (h : Coherent G .three c R) (ha : ∀ x, c x ∈ A) :
    R.edges.card ≤ n + n*A.card := by
  have sub : R.dict ⊆ univ ×ˢ A := by
    intro a mem
    obtain ⟨x,y,rfl,_⟩ := h.sound _ mem
    exact mem_product.mpr ⟨mem_univ _,ha y⟩
  have b := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fin] at b
  exact h.count.trans (Nat.add_le_add (spoke_count s _) b)

theorem saved_five (s : Simple G) (h : Coherent G .five c R) (ha : ∀ x, c x ∈ A) :
    R.edges.card ≤ n + A.card^2 := by
  have sub : R.dict ⊆ A ×ˢ A := by
    intro a mem
    obtain ⟨x,y,rfl,_⟩ := h.sound _ mem
    exact mem_product.mpr ⟨ha x,ha y⟩
  have b := card_le_card sub
  rw [card_product,← pow_two] at b
  exact h.count.trans (Nat.add_le_add (spoke_count s _) b)

end Spanning
