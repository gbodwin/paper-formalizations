import PathDiscrepancy.Chaining
import PathDiscrepancy.Pay

namespace PathDiscrepancy.Entropy
open Finset Packing Ordered
universe u
variable {V : Type u} [DecidableEq V] {P : Finset (List V)} {U : Finset V}
variable {A : Finset (Sym2 V)} {B s : ℕ}

theorem color_step (ext : Rule.{u} B) (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (enough : 6*B*(volume U A)^2 ≤ A.card * 256^s) :
    ∃ D ⊆ A, 10 * (A \ D).card ≤ 9*A.card ∧
      ∃ c : Sym2 V → Bool, ∀ p ∈ P, (linearAnswer D (Edges.row p) c).natAbs ≤ 14*4^s := by
  let H := max s (volume U A)
  have small : s ≤ H := le_max_left _ _
  choose N inside size cover using fun j : ℕ => nets sub nd comp A (16^j)
  have inc : ∀ x ∈ P.image (active A), x ⊆ A := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact inter_subset_left
  obtain ⟨F,count,data,edge⟩ := layers inc N inside size cover
  obtain ⟨D,subD,few,c,test⟩ := ext A H s small F (fun j _ => data j)
    (pay small F count enough)
  have last := terminal _ H (le_max_right _ _) N size
  have good := chain small N F last (fun j _ => edge j) test
  refine ⟨D,subD,few,c,fun p hp => ?_⟩
  obtain ⟨y,hy,close⟩ := cover 0 _ (mem_image_of_mem (active A) hp)
  have val := near_zero close (good y hy)
  simpa only [linearAnswer_eq,active,← inter_assoc,inter_eq_left.mpr subD] using val

end PathDiscrepancy.Entropy
