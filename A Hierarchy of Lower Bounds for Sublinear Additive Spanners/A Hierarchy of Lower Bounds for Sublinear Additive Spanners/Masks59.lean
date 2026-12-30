import Disjoint59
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

def descend (t : ℕ) : Keys (Site F J) (Site F J) (Expanded F J t V) :=
  fun z x y => ∃ q : Query F J, z=request F J q ∧ ∃ i, 0 < i ∧ i<2*l ∧ ∃ u v,
    x=put F J t i (site F J q i) u ∧ y=put F J t i (site F J q i) v ∧ K (child F J p s q) u v

theorem listed {q : Query F J} (h : child F J p s q ∈ A) : request F J q ∈ chosen F J p s A := by
  refine Finset.mem_image.mpr ⟨(q.x,⟨_,h⟩),Finset.mem_univ _,?_⟩
  simp [request,decode,child]

include M in
theorem reverseKey {z x y} (m : descend F J p s K t z x y) : descend F J p s K t z y x := by
  obtain ⟨q,rfl,i,g,a,u,v,rfl,rfl,w⟩ := m
  exact ⟨q,rfl,i,g,a,v,u,rfl,rfl,M.swap _ _ _ w⟩

include M in
theorem permitted (f : Site F J × Site F J → Prop) (x y : Expanded F J t V) :
    product F J P p s B t f x y ↔ product F J P p s B t (fun _ => True) x y ∧
      ∀ z, descend F J p s K t z x y → f z := by
  constructor
  · intro e
    refine ⟨more F J P p s B (fun _ _ => trivial) _ _ e,?_⟩
    rintro _ ⟨q,rfl,i,g,a,u,v,rfl,rfl,w⟩
    have e' : inner F J p s B f i (site F J q i) u v := e.elim
      (piecePut F J P g a) (fun k => B.sym _ _ _ (piecePut F J P g a k))
    exact ((M.cuts _ _ _).mp e').2 _ w q rfl rfl
  have pass {x y} (e : Piece F J P t (inner F J p s B (fun _ => True)) x y)
      (ok : ∀ z, descend F J p s K t z x y → f z) :
      Piece F J P t (inner F J p s B f) x y := by
    cases e with
    | part h => exact .part h
    | @inner i x u v g a b =>
      refine .inner g a ((M.cuts _ _ _).mpr ⟨B.mono _ _ (fun _ _ => trivial) _ _ b,?_⟩)
      rintro z h q rfl rfl
      exact ok _ ⟨q,rfl,i,g,a,u,v,rfl,rfl,h⟩
  rintro ⟨e,m⟩
  exact e.elim (fun w => Or.inl (pass w m)) (fun w => Or.inr
    (pass w (fun z k => m z (reverseKey F J p s B K M k))))

end Tower
end
