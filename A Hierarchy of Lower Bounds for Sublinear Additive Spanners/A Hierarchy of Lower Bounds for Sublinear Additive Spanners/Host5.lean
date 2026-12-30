import Restricted5
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Fintype Finset
variable {k n x y q a b c C : ℕ}

def Model (l γ k n x y q : ℕ) :=
  ∃ (V X Y : Type) (_ : Fintype V) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty V)
    (a : X ↪ V) (b : Y ↪ V) (A : Finset (X × Y)) (h : ℕ)
    (B : Basis V a b A (dist l γ k) ((2*l-1)^k)),
    (∀ i j, a i ≠ b j) ∧ Fintype.card V=n ∧ Fintype.card X=x ∧ Fintype.card Y=y ∧ A.card=q ∧
    h≤dist l γ k ∧ dist l γ k-h≤(γ-1)*(2*l-1)^k ∧ Nonempty (Floor B h) ∧
    Upper.Girth (masked B (fun _ => True)) γ

theorem host [Fintype V] {G : Graph V} {S T : Finset V}
    (g : Tall G γ) (hn : 0<Fintype.card V)
    (deg : ∀ z, t+γ+1 ≤ (Upper.nbr G univ z).card)
    (depth : a+b+1=γ) (slot : Disjoint S T)
    (hx : Fintype.card V ≤ C*(S.card*t^a)) (hy : Fintype.card V ≤ D*(T.card*t^b))
    (hc : 0<c)
    (budget : 2*((C+1)*(D+1))*(S.card*T.card*γ) ≤ c*(Fintype.card V*t)) (l : ℕ) :
    ∃ q, Model l γ 0 (Fintype.card V) S.card T.card q ∧
        Fintype.card V*t≤2*((C+1)*(D+1))*(2*(q*γ*(2*c)*γ)) := by
  obtain ⟨U,Z,A,B,h1,h2,s,tall,e,r,u,_⟩ := Terminal.actual g hn deg depth slot hx hy hc budget
  refine ⟨A.card,?_,r.trans (Nat.mul_le_mul_left _ u)⟩
  unfold Model
  rw [show dist l γ 0=γ by simp [dist],pow_zero]
  have sep (x : ↥U) (y : ↥Z) : x.val≠y.val := fun h =>
    disjoint_left.mp s x.property (h.symm ▸ y.property)
  exact ⟨V,↥U,↥Z,inferInstance,inferInstance,inferInstance,Fintype.card_pos_iff.mp hn,
    ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩,⟨Subtype.val,fun _ _ h => Subtype.ext h⟩,A,1,B,
    sep,rfl,by simpa using h1,by simpa using h2,rfl,by omega,by simp,row B sep,firstGirth B tall e⟩

theorem output {N z : ℕ} {f : ℕ → ℝ} (s : Model l γ k n x y q) (le : n≤N)
    (O : High.Oracle (Fin N) γ f z)
    (hf : f (dist l γ k)<((dist l γ k+2*(2*l-1)^k:ℕ):ℝ)) : q≤z := by
  obtain ⟨V,X,Y,cv,cx,cy,hv,a,b,A,h,B,_,rfl,_,_,rfl,_,_,_,g⟩ := s
  obtain ⟨ι⟩ : Nonempty (V ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact le)
  exact restricted B g ι O hf
end Tower
end
