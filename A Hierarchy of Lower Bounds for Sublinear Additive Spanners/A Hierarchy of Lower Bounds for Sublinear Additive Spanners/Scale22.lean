import Marked59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype
variable {n x y q m k : ℕ}

def Rates (l : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,p,Q,_ => Q=p*p
  | k+1,p,Q,D => ∃ (F : Alphabet l) (q z : ℕ),
      p=F.modulus*F.modulus ∧ Q=p*q ∧ F.modulus≤card (Label F)*D ∧ z≤D ∧
      Rates l k (card (Label F)) q z

theorem lower22 {p} (s : Rates l k p q D) : p^2≤q*D^(2*k) := by
  induction k generalizing p q D with
  | zero => rw [Rates] at s; simp [s,pow_two]
  | succ k ih =>
    rw [Rates] at s
    obtain ⟨F,q,z,rfl,rfl,h,g,e⟩ := s
    rw [pow_two, mul_assoc (F.modulus*F.modulus) q]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ (card (Label F)*D)^2 := by rw [pow_two];exact Nat.mul_le_mul h h
      _ = (card (Label F))^2*D^2 := mul_pow _ _ _
      _ ≤ q*D^(2*k)*D^2 := Nat.mul_le_mul_right _
        ((ih e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)))
      _ = _ := by rw [Nat.mul_succ,pow_add,mul_assoc]

def Actual (l k p q : ℕ) :=
  ∃ (V X : Type) (_ : Fintype V) (_ : Fintype X), Realizes l k V X q ∧ card X=p

theorem actualNext {p} (hl : 2≤l) (h : Actual l k p q) (hp : 0<p)
    (g : card (Label F)=p) : Actual l (k+1) (F.modulus*F.modulus) (F.modulus*F.modulus*q) := by
  obtain ⟨V,X,cv,cx,r,rfl⟩ := h
  have e : card X≤card V := by
    obtain ⟨a,_⟩ := r;exact card_le_of_injective _ a.injective
  let : Inhabited V := ⟨Classical.choice (card_pos_iff.mp (hp.trans_le e))⟩
  exact ⟨_,_,inferInstance,inferInstance,recurse F hl (equivOfCardEq g) r,by simp [Site]⟩

theorem twoScales (hl : 2≤l) (v : 3≤h) (u : (l+2)^(2*h+3) ≤ m) :
    ∃ (x y p q : ℕ) (I J : Alphabet l),
      0<p ∧ x=m^(h+3) ∧ y=(m^2)^(h+6) ∧ I.modulus=x ∧ J.modulus=y ∧ x<y ∧ p=y*y ∧
      x=card (Label I)*m^3 ∧ y=card (Label J)*m^6 ∧ card (Label J)=x*x ∧
      q=p*(x*x*(card (Label I)*card (Label I))) ∧
      Actual l 2 p q ∧ Rates l 2 p q (m^6) ∧ q*(m^6)^4=p^2*m^6 := by
  have hm : 1<m := lt_of_lt_of_le (one_lt_pow₀ (by omega) (by omega)) u
  have g : (l+2)^(2*(h+3)+3) ≤ m^2 := by
    apply le_trans _ (Nat.pow_le_pow_left u 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let I := Radix.dense hl u
  let J := Radix.dense hl g
  let b := card (Label I)
  let x := I.modulus
  let y := J.modulus
  have hx : x=b*m^3 := by
    unfold b I;rw [Radix.count];exact pow_add _ _ _
  have hy : y=card (Label J)*m^6 := by
    unfold J;rw [Radix.count]
    change (m^2)^(h+3+3)=_
    rw [pow_add (m^2) (h+3)];ring
  have z : card (Label J)=x*x := by
    unfold J;rw [Radix.count]
    change (m^2)^(h+3)=m^(h+3)*m^(h+3)
    rw [← pow_mul,mul_comm 2,pow_mul,pow_two]
  have hb : 0<b := by unfold b I;rw [Radix.count];positivity
  have hX : 0<x := by rw [hx];positivity
  have hY : x<y := by
    rw [hy,z,mul_assoc]
    exact lt_mul_of_one_lt_right hX
      ((one_lt_pow₀ (by omega : 1<m) (by decide : (6:ℕ)≠0)).trans_le
        (Nat.le_mul_of_pos_left _ hX))
  have base : Actual l 0 b (b*b) := by
    exact ⟨Bool × Label I,Label I,inferInstance,inferInstance,initial l _,rfl⟩
  have inner := actualNext I hl base hb rfl
  have pos : 0<y := hX.trans hY
  refine ⟨x,y,y*y,y*y*(x*x*(b*b)),I,J,by positivity,rfl,rfl,rfl,rfl,hY,rfl,hx,hy,z,rfl,
    actualNext J hl inner (by change 0<x*x;positivity) z,?_,?_⟩
  · rw [Rates]
    refine ⟨J,_,m^3,rfl,rfl,hy.le,Nat.pow_le_pow_right (by omega) (by decide),?_⟩
    rw [z,Rates]
    exact ⟨I,_,m^3,rfl,rfl,hx.le,le_rfl,rfl⟩
  rw [hy,z,hx]
  ring

end Tower
end
