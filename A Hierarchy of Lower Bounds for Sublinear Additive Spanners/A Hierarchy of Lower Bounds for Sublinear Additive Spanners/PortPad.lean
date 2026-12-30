import PortTrade
import Hierarchy.HopPad
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

variable {n p q N : ℕ}

include hl in
theorem construct (c : Counts l K n p q) :
    ∃ (V U S : Type) (_ : Inhabited V) (_ : Fintype V) (_ : Fintype U) (_ : Fintype S)
      (C : Box V U K) (T : Data C l S), Built l C ∧ Valid T ∧ Fintype.card V=n ∧
        Fintype.card U=p ∧ Fintype.card S=q := by
  induction c with
  | base A =>
    refine ⟨First A,X A,Request A,inferInstance,inferInstance,inferInstance,inferInstance,
      firstBox A hl,firstData A hl,.base A hl,firstChain A hl,?_⟩
    simp only [First,X,Request,Fintype.card_prod,Fintype.card_fin,and_self]
  | stage A _ ih =>
    obtain ⟨V,U,S,w,v,u,t,C,T,b,g,a,e,r⟩ := ih
    let f : Letter A ≃ U := Fintype.equivOfCardEq e.symm
    refine ⟨(layout A f).Vert V,Start A,Next A S,⟨(layout A f).put default default⟩,
      inferInstance,inferInstance,inferInstance,nextBox A f C hl,nextData T A hl f,
      .next A f C hl b,grow T A hl f g,?_⟩
    rw [size A hl f,a]
    simp only [Start,X,Next,Fintype.card_prod,Fintype.card_fin,r,and_self]

include hl in
/-- Every exact finite size certificate gives the hop bound on any
larger order, by padding only with isolated vertices. -/
theorem padded (c : Counts l K n p q) (fit : n ≤ N) :
    ∃ G : Weighted (Fin N), ∀ (H : Finset (Fin N × Fin N)) (β : ℕ) (ε : ℝ),
      2*H.card < q → G.Hopset H β ε → (2*K+1)*β ≤ (l-1)^K →
      2*((l+1)^(K-1):ℕ) ≤ ε*(distance l K : ℝ) := by
  obtain ⟨V,U,S,w,v,u,t,C,T,b,g,a,_,r⟩ := construct hl c
  obtain ⟨i⟩ : Nonempty (V ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by rw [a,Fintype.card_fin];exact fit)
  refine ⟨C.graph.pad i,?_⟩
  intro H β ε m f h
  obtain ⟨D,j,z⟩ := C.graph.shrink i f
  exact finiteBound T b g (by omega) z h
end Ports
end
