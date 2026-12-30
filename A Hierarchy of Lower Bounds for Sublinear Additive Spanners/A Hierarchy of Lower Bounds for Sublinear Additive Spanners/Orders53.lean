import Grow53
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Hierarchy.Upper Fintype Finset Filter
variable {m k a b n x y C i j q : ℕ}

theorem charge (s : Model l γ k n x y q) (p : ℕ)
    (ht : 0<t) (u : (4*l+4)*t ≤ m) :
    total l t n p x y ≤ m*(p*n) := by
  obtain ⟨V,X,Y,cv,cx,cy,hv,A,B,_,_,_,_,rfl,rfl,rfl,_⟩ := s
  have h := Fintype.card_pos (α:=V)
  have v := Fintype.card_le_of_injective _ A.injective
  have w := Fintype.card_le_of_injective _ B.injective
  let N := Fintype.card V
  unfold total
  calc
    _ ≤ 2*p*N+(2*l*(p*N)+l*(p*(N+N))*t) := by
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add v w)))
            (Nat.sub_le _ _)))
    _ = (2+2*l+2*l*t)*(p*N) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by nlinarith) u)

theorem raiseBounds (hg : 0<γ) (hl : 2≤l)
    (u : (4*l+4+γ)^budgetExp γ h (k+1)≤m)
    (s : Model l γ k n (m^x) (m^y) q) (e : x+y=portsExp γ h k)
    (v : n≤m^envelope γ h k) (w : m^High.demand γ h k≤q) :
    ∃ n x y q, Model l γ (k+1) n (m^x) (m^y) q ∧ x+y=portsExp γ h (k+1) ∧
      n≤m^envelope γ h (k+1) ∧ m^High.demand γ h (k+1)≤q := by
  have hm : 0<m := lt_of_lt_of_le (by positivity) u
  have old := (Nat.pow_le_pow_right (by omega : 0<4*l+4+γ) (prevExp γ h k)).trans u
  have g (i : ℕ) (a : i≤portsExp γ h k) : (l+2)^(2*i+3) ≤ m :=
    (Nat.pow_le_pow_left (by omega : l+2≤4*l+4+γ) _).trans
      ((Nat.pow_le_pow_right (by omega : 0<4*l+4+γ) (by unfold budgetExp;omega)).trans old)
  have a := g x (by omega)
  have b := g y (by omega)
  let U := Radix.dense hl a
  let V := Radix.dense hl b
  let i := portsExp γ h k+6
  have eq : U.modulus*V.modulus=m^i := by
    change m^(x+3)*m^(y+3)=_
    rw [← pow_add,show x+3+(y+3)=i by unfold i;omega]
  have step := raiseModel U V hl hg s (Radix.count hl a) (Radix.count hl b)
    (Nat.pow_pos hm) (Nat.pow_pos hm)
  rw [eq] at step
  refine ⟨_,_,_,_,step,by rw [portsExp,two_mul],?_,?_⟩
  · have budget : (4*l+4)*(γ*(2*l-1)^(k+1))≤m := by
      rw [← mul_assoc]
      apply le_trans _ old
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0<4*l+4+γ)
        (show 2+(k+1)≤budgetExp γ h k by unfold budgetExp;omega))
      rw [pow_add _ 2,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) _)
    apply le_trans (charge s _ (Nat.mul_pos hg (Nat.pow_pos (by omega))) budget)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v))
    rw [← mul_assoc,mul_comm m,← pow_succ,← pow_add]
    apply Nat.pow_le_pow_right hm
    have := (compareExp hg h k).2
    unfold envelope i
    rw [High.cost]
    omega
  rw [High.dem_step,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hm ((compareExp hg h k).1.trans (Nat.le_add_right _ 6))) w

theorem family53 (hg : 0<γ) (gc : Conjecture γ) (h k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, 2≤l → (4*l+4+γ)^budgetExp γ h k≤m →
      ∃ n x y q, Model l γ k n (m^x) (m^y) q ∧ x+y=portsExp γ h k ∧
        n≤m^envelope γ h k ∧ m^High.demand γ h k≤q := by
  induction k with
  | zero =>
    obtain ⟨C,hc,H⟩ := gc
    filter_upwards [initialCase hg hc (a:=γ-1-γ/2) (b:=γ/2) (by omega) H h] with m u
    exact fun l _ _ => u l
  | succ k ih =>
    filter_upwards [ih] with m h
    intro l hl u
    obtain ⟨n,x,y,q,s,e,v,w⟩ := h l hl
      ((Nat.pow_le_pow_right (by omega : 0<4*l+4+γ) (prevExp _ _ _)).trans u)
    exact raiseBounds hg hl u s e v w
end Tower
end
