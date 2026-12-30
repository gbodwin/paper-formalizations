import RoundSize
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype
variable {p q k : ℕ} {D T : ℝ}
theorem allOrders27 (hl : 2≤l) (hp : 0<p) (s : Rounded l k p q D T) :
    ∃ (V X : Type) (_ : Fintype V) (_ : Fintype X),
      Census l k V X q ∧ card X=p ∧ (card V:ℝ)≤2*(2*l:ℝ)^(k+1)*(p:ℝ)^power27 k := by
  induction k generalizing p q with
  | zero =>
    rw [Rounded] at s
    exact census27 (D:=1) hl hp (by rw [Rates];exact s)
  | succ k ih =>
    rw [Rounded] at s
    obtain ⟨F,q,eq,rfl,g,_,w⟩ := s
    have le : F.modulus*F.modulus≤p := by rw [eq];exact Nat.sqrt_le _
    have m : 0<F.modulus := by rw [eq];exact Nat.sqrt_pos.mpr hp
    have a : 0<card (Label F) := by
      by_contra! b
      rw [Nat.eq_zero_of_le_zero b,Nat.cast_zero,zero_mul] at g
      exact (not_le_of_gt (by exact_mod_cast m : (0:ℝ)<F.modulus)) g
    obtain ⟨V,X,c,b,v,e,j⟩ := ih a w
    have y : card X ≤ card V := by
      obtain ⟨i,_⟩ := v;exact card_le_of_injective _ i.injective
    let : Inhabited V := ⟨Classical.choice (card_pos_iff.mp (a.trans_le (e ▸ y)))⟩
    rw [pow_two F.modulus]
    refine ⟨_,_,inferInstance,inferInstance,Dummy.enlarge
      (nextCensus F hl (equivOfCardEq e.symm) v) (p-F.modulus*F.modulus),?_,?_⟩
    · simp only [Site,card_sum,card_prod,card_fin];omega
    rw [card_sum,card_prod,card_bool,card_fin,Unequal.count,Nat.cast_add,
      Nat.cast_mul (2:ℕ),Nat.cast_ofNat]
    exact scaleVertex (by positivity) (power27_ge _) (Nat.mul_pos m m) le
      (vertices27 hl a (letterBound F hl) j) (Nat.le_add_right _ _)

theorem allEdges27 (hl : 2≤l) (hp : 0<p) (s : Rounded l k p q D T) :
    ∃ (V X : Type) (_ : Fintype V) (_ : Fintype X)
      (a b : X ↪ V) (A : Finset (X × X)) (B : Basis V a b A (dist l 1 k) ((2*l-1)^k)),
      card X=p ∧ (card V:ℝ)≤2*(2*l:ℝ)^(k+1)*(p:ℝ)^power27 k ∧ A.card=q ∧
      Orders B ∧ (∃ (Z : Type) (tag : V → Option Z), Tally tag B) ∧
      ((2*l-1:ℕ):ℝ)^k*(p:ℝ)^2 ≤ (Finset.univ.filter (fun e : Sym2 V =>
        ∃ x y, x≠y ∧ allEdges B x y ∧ e=s(x,y))).card * (D*T)^(2*k) := by
  obtain ⟨V,X,b,c,⟨u,v,A,B,_,e,_,_,o,g,t⟩,m,n⟩ := allOrders27 hl hp s
  refine ⟨V,X,b,c,u,v,A,B,m,n,e,o,t,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (roundedLoss s) (by positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast countEdges g)
    (by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _)

end Tower
end
