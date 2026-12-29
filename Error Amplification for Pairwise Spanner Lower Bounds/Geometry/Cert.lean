import Geometry.Trees
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry.Grid
noncomputable section
variable {C D : Type} {a r k F H U : ℕ}
variable (g : Grid C D a r k F H U)
open Bundle

def graph := g.outer.graph (g.inner.graph g.core)
def term (p : Port D a r k) : Total C D a r k H U := root p
def edges : Index D a r k F ↪ Sym2 (Total C D a r k H U) where
  toFun w := ((g.arc w).map Sum.inl).map Sum.inl
  inj' := fun _ _ h => g.embed.injective
    (Sym2.map.injective Sum.inl_injective (Sym2.map.injective Sum.inl_injective h))

theorem expose (w : Index D a r k F) :
    Nonempty (Exposure g.graph (term (port (false,w.1))) (term (port (true,w.1))) (g.edges w)) := by
  obtain ⟨p,hp⟩ := g.outer.reach (hub (false,w.1)) (hub (true,w.1))
    (g.inner.reach (false,w.1) (true,w.1) (G := g.core) (d := F) (g.walk w.1))
  have good := g.outer.transfer (g.inner.transfer (g.valid w) (g.inner_ok w)) (g.outer_ok w)
  have hp' := g.pos w.1.1.1
  let L := g.outer.extend
    (g.inner.extend (g.color w) (g.middle w) (fun b => g.speed w (port b)))
    (g.top w) (fun z => g.speed w z.1)
  refine ⟨⟨L.val,g.M w.1.1.1,by omega,{x | L.side x},⟨rfl,rfl⟩,
    fun h => Bool.noConfusion h.2,p,?_,fun x y h => (good x y h).1,fun x y h => (good x y h).2⟩⟩
  change (g.top w).val (port (true,w.1)) =
    (g.top w).val (port (false,w.1)) + g.M w.1.1.1*p.length
  rw [hp]
  simp [top,val,port,sel]
  ring

include g in
theorem supply [Fintype C] [Fintype D] {n s i j : ℕ} {L : ℝ}
    (size : Fintype.card C + (2*r*Fintype.card D*a*(r*k) + 2*Fintype.card D*a*(r*k)^2*H)
      + (2*Fintype.card D*a*(r*k) + 2*r*Fintype.card D*a*(r*k)*U) ≤ n)
    (terms : 2*Fintype.card D*a*(r*k) ≤ s)
    (price : (n : ℝ)^i * (s : ℝ)^j ≤ (L*((Fintype.card D*a*(r*k)^2*F : ℕ) : ℝ))^11) :
    Supply n s i j L := by
  let S : Finset (Total C D a r k H U) := univ.image term
  refine ⟨_,_,inferInstance,inferInstance,g.graph,S,g.edges,?_,?_,?_,?_⟩
  · apply le_trans _ size
    simp only [Inner,Node,Branch,Port,Hub,Track,Group,Key,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact le_of_eq (by ring)
  · apply le_trans card_image_le
    rw [card_univ]
    apply le_trans _ terms
    simp only [Port,Group,Key,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact le_of_eq (by ring)
  · intro x
    exact ⟨_,mem_image_of_mem _ (mem_univ _),_,mem_image_of_mem _ (mem_univ _),g.expose x⟩
  · have cards : Fintype.card (Index D a r k F) = Fintype.card D*a*(r*k)^2*F := by
      simp only [Index,Track,Group,Key,Fintype.card_prod,Fintype.card_fin]
      ring
    rw [cards]; exact price
end
end Geometry.Grid
