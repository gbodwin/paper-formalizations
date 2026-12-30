import Vertices27
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype
variable {k p q : ℕ}
theorem census27 (hl : 2≤l) (hp : 0<p) (s : Rates l k p q D) :
    ∃ (V X : Type) (_ : Fintype V) (_ : Fintype X),
      Census l k V X q ∧ card X=p ∧ (card V:ℝ)≤2*(2*l:ℝ)^(k+1)*(p:ℝ)^power27 k := by
  induction k generalizing p q D with
  | zero =>
    rw [Rates] at s
    subst q
    refine ⟨Bool × Fin p,Fin p,inferInstance,inferInstance,?_,card_fin _,?_⟩
    · simpa only [card_fin] using firstCensus l (Fin p)
    norm_num [power27]
    have : (2:ℝ)≤l := by exact_mod_cast hl
    gcongr
    linarith
  | succ k ih =>
    rw [Rates] at s
    obtain ⟨F,q,z,rfl,rfl,h,_,f⟩ := s
    have a : 0<card (Label F) := Nat.pos_of_mul_pos_right
      (lt_of_lt_of_le (Nat.pos_of_mul_pos_right hp) h)
    obtain ⟨V,X,c,b,w,e,j⟩ := ih a f
    have y : card X ≤ card V := by
      obtain ⟨i,_⟩ := w;exact card_le_of_injective _ i.injective
    let : Inhabited V := ⟨Classical.choice (card_pos_iff.mp (a.trans_le (e ▸ y)))⟩
    refine ⟨_,_,inferInstance,inferInstance,nextCensus F hl (equivOfCardEq e.symm) w,
      by simp [Site],?_⟩
    rw [Unequal.count]
    exact vertices27 hl a (letterBound F hl) j

theorem density27 (hl : 2≤l) (hp : 0<p) (s : Rates l k p q D) :
    ∃ (V X : Type) (_ : Fintype V) (_ : Fintype X)
      (a b : X ↪ V) (A : Finset (X × X)) (B : Basis V a b A (dist l 1 k) ((2*l-1)^k)),
      card X=p ∧ (card V:ℝ)≤2*(2*l:ℝ)^(k+1)*(p:ℝ)^power27 k ∧ A.card=q ∧
      Orders B ∧ (∃ (Z : Type) (tag : V → Option Z), Tally tag B) ∧
      (2*l-1)^k*p^2 ≤ (Finset.univ.filter (fun e : Sym2 V =>
        ∃ x y, x≠y ∧ allEdges B x y ∧ e=s(x,y))).card * D^(2*k) := by
  obtain ⟨V,X,b,c,⟨u,v,A,B,_,e,_,_,o,g,t⟩,m,n⟩ := census27 hl hp s
  refine ⟨V,X,b,c,u,v,A,B,m,n,e,o,t,?_⟩
  apply le_trans (Nat.mul_le_mul_left _ (lower22 s))
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (countEdges g)

end Tower
end
