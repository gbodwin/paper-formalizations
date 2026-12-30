import Masks59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y) (B : Basis V left right A d r)

variable (K : Keys X Y V) (M : Matches B K)
variable [Inhabited V] (L : Floor B h)
  (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
  (hl : 2≤l) (ht : 0<t) (lo : h ≤ d) (slack : (2*l-1)*(d+2*r-h)≤2*t)
  (hr : 0<r) (hd : 0<d)

include M L a b hl ht lo slack hr hd in

theorem matchStep :
    Matches (promote F J P p s B L lo slack a b hl ht) (descend F J p s K t) := by
  refine ⟨promoteOrdered F J P p s B L a b hl ht lo slack hr hd M.order,
    fun _ _ _ => reverseKey F J p s B K M,?_,?_,permitted F J P p s B K M⟩
  · rintro _ _ _ ⟨q,rfl,_,_,_,u,v,_,_,e⟩
    exact listed F J p s (M.valid _ _ _ e)
  rintro _ _ _ ⟨q,rfl,i,g,c,u,v,rfl,rfl,e⟩
  have w := M.valid _ _ _ e
  have z := install F J P p s B L a b hl ht lo slack hr hd q w
  have o : Rigid (allEdges B) (P.left q.a) (P.right q.b) d := by rw [a,b];exact M.order _ w
  have k : Uses (allEdges B) (P.left q.a) (P.right q.b) d u v := by rw [a,b];exact M.occurs _ _ _ e
  change Uses (product F J P p s B t (fun _ => True)) _ _ _ _ _
  rw [allProduct]
  rcases k with k|k
  · exact liftFollows F J P z o g c k
  exact Or.symm (liftFollows F J P z o g c k)

end Tower
end
