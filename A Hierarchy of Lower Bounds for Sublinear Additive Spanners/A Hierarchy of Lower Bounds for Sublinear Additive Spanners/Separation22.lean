import Stair22
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Jump
open Fintype Filter

theorem slowXi (k : ℕ) : ∀ᶠ n : ℕ in atTop, xi n^k≤n := by
  filter_upwards [eventually_ge_atTop (edge (6*k)+1)] with n hn
  have j : 6*k < ix n := (strictMono_nat_of_lt_succ climb).lt_iff_lt.mp
    (lt_of_lt_of_le hn (Nat.find_spec (cover n)))
  obtain ⟨i,e⟩ : ∃ i, ix n=i+1 := ⟨ix n-1,by omega⟩
  have lo : edge i<n := not_le.mp (Nat.find_min (cover n) (show i < ix n by omega))
  have h : i<2^i := Nat.lt_pow_self (by decide)
  apply le_trans _ lo.le
  rw [xi,e,nextRadix,← pow_mul,← pow_mul,edge]
  apply Nat.pow_le_pow_right (by have := (large i).2.2;omega)
  unfold dim;omega

theorem separation (C : ℕ) :
    ∃ (x y p q : ℕ) (I J : Alphabet 2), x=edge C ∧ y<edge (C+1) ∧ C<x ∧ x<y ∧ p=y*y ∧
      I.modulus=x ∧ J.modulus=y ∧ card (Label J)=x*x ∧
      x=card (Label I)*xi x ∧ y=card (Label J)*xi y ∧
      q=p*(x*x*(card (Label I)*card (Label I))) ∧
      Actual 2 2 p q ∧ Rates 2 2 p q (xi y) ∧
      C*p^2 < q*(xi y)^4 := by
  let m := (radix C)^2
  have v := (large C).1
  have u : (2+2)^(2*dim C+3) ≤ m := by
    unfold m radix;rw [← pow_mul];exact Nat.pow_le_pow_right (by decide : 0<4) (by omega)
  obtain ⟨x,y,p,q,I,J,r,hx,hy,w,z,g,b,a,f,k,l,t,d,e⟩ := twoScales (by decide : 2≤2) (by omega : 3≤dim C) u
  have xeq : x=edge C := by rw [hx,edge];unfold m;rw [← pow_mul];ring_nf
  have yle : y<edge (C+1) := by
    rw [hy,edge,nextDim,nextRadix]
    unfold m
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (one_lt_pow₀ (large C).2.2 (by decide : (2:ℕ)≠0)) (by omega)
  have ix1 : ix x=C := xeq ▸ exactXi C
  have ix2 := floor yle.le (xeq ▸ g)
  have fx : xi x=m^3 := by rw [xi,ix1];unfold m;ring
  have fy : xi y=m^6 := by rw [xi,ix2,nextRadix]
  refine ⟨x,y,p,q,I,J,?_⟩
  rw [fx,fy]
  have u1 := (large C).2.1
  have low : C<x := u1.trans_le (by rw [xeq];exact Nat.le_self_pow (by omega : 2*dim C+6≠0) _)
  refine ⟨xeq,yle,low,g,b,w,z,k,a,f,l,t,d,?_⟩
  rw [e,mul_comm (p^2)]
  have l : C<m^6 := u1.trans_le ((Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans
    (Nat.le_self_pow (by decide : (6:ℕ)≠0) _))
  exact Nat.mul_lt_mul_of_pos_right l (by positivity)
end Jump

end Tower
end
