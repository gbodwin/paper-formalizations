import Spanning.EvenMap

namespace Spanning.Shuffle.EvenMap
open Finset
variable {A B U : Type} [DecidableEq B] [DecidableEq U] {E : Finset A} {F : Finset B}
  {f : A → B} {m : ℕ}

theorem add_left (h : EvenMap E F f m) (R : Finset U) :
    EvenMap (R ×ˢ E) (R ×ˢ F) (fun z => (z.1,f z.2)) m := by
  refine ⟨h.pos,fun z hz => ?_,fun y hy => ?_⟩
  · obtain ⟨a,b⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨a,h.safe _ b⟩
  · obtain ⟨a,b⟩ := mem_product.mp hy
    have u : ((R ×ˢ E).filter fun z => (z.1,f z.2) = y) =
        {y.1} ×ˢ (E.filter fun x => f x = y.2) := by
      ext z
      simp only [mem_filter,mem_product,Prod.ext_iff,mem_singleton]
      exact ⟨fun v => ⟨v.2.1,v.1.2,v.2.2⟩,fun v => ⟨⟨v.1.symm ▸ a,v.2.1⟩,v.1,v.2.2⟩⟩
    rw [u,card_product,card_singleton,one_mul,h.fibers _ b]

end Spanning.Shuffle.EvenMap
