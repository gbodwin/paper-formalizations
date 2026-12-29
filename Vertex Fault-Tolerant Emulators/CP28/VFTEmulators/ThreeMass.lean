import VFTEmulators.ThreeFresh
namespace VFTEmulators.FilterFan
open Finset VFTEmulators.Inter Chrono
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {S : Graph V} {k : ℕ} (D : View B S k) (τ : ℕ)
  (h : List (Sym2 V)) (b : ℕ) (w : V) (X : Finset V) (J : Finset (V × V))

theorem mass_lower {P : Finset (V × V)}
    (inc : ∀ x ∈ X, ∀ q ∈ J, (x,q.2) ∈ P)
    (xw : ∀ x ∈ X, Adj h.toFinset x w)
    (ay : ∀ q ∈ J, Adj h.toFinset w q.1 ∧ Adj h.toFinset q.1 q.2)
    (loc : ∀ x ∈ X, ∀ q ∈ J, localAt b h [x,w,q.1,q.2]) :
    X.card * J.card ≤ ∑ uv ∈ P, (localWords h b 2 uv).card := by
  let key := fun z : (V × V) × List.Vector V (2+2) =>
    (z.1.1,(z.2.get 2,z.1.2))
  let T := P.sigma (localWords h b 2)
  let enc := fun z : (_ : V × V) × List.Vector V (2+2) => key (z.1,z.2)
  have sub : X ×ˢ J ⊆ T.image enc := by
    rintro ⟨x,a,y⟩ m
    obtain ⟨hx,g⟩ := mem_product.mp m
    refine mem_image.mpr ⟨⟨(x,y),⟨[x,w,a,y],rfl⟩⟩,mem_sigma.mpr ⟨inc x hx _ g,?_⟩,rfl⟩
    refine mem_filter.mpr ⟨mem_univ _,rfl,rfl,?_,loc x hx _ g⟩
    exact List.isChain_cons_cons.mpr ⟨xw x hx,List.isChain_cons_cons.mpr ⟨(ay _ g).1,
      List.isChain_cons_cons.mpr ⟨(ay _ g).2,by simp⟩⟩⟩
  rw [← card_product,← card_sigma]
  exact (card_le_card sub).trans card_image_le
end
end VFTEmulators.FilterFan
