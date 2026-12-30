import Hierarchy.GirthPremise
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper Fintype Filter
noncomputable section
variable {γ h m r k : ℕ}

def len (γ r k : ℕ) := (k*(r+1)+γ)*r^k
theorem len_step (γ r k : ℕ) :
    Product.dist (len γ r k) (r^k) r = len γ r (k+1) := by
  unfold Product.dist len
  ring

theorem dem_step (γ h k : ℕ) : demand γ h (k+1) = demand γ h k + demand γ h k := by
  unfold demand;ring

theorem wide (γ h k : ℕ) : demand γ h k ≤ width γ h k := by
  induction k with
  | zero =>
    simp only [width,demand,left,right,pow_zero]
    exact le_of_eq_of_le (by ring : (γ+1)*1*h = h*γ+h) (by omega)
  | succ k ih =>
    rw [dem_step,width]
    omega

theorem node_bound {P V X : Type} [Fintype P] [Fintype V] [Fintype X]
    (hm : 0 < m) (hs : (r+2)*(r*r^k+3) ≤ m)
    (hp : card P ≤ m^cost γ h k) (hv : card V ≤ m^cost γ h k)
    (hx : card X ≤ m^(width γ h k + 3)) :
    card (Product.Node P V X r (r^k)) ≤ m^cost γ h (k+1) := by
  rw [node_card]
  have hv' : card V+1 ≤ 2*m^cost γ h k := by
    have : 0 < m^cost γ h k := by positivity
    omega
  calc
    _ ≤ (r+2)*(card X*(2*m^cost γ h k)) + (r+2)*(card X*m^cost γ h k)*(r*r^k+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv'))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hp)))
    _ = (r+2)*(r*r^k+3)*card X*m^cost γ h k := by ring
    _ ≤ m*m^(width γ h k + 3)*m^cost γ h k := Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hx)
    _ ≤ _ := by
      rw [← pow_succ',← pow_add,cost]
      exact Nat.pow_le_pow_right hm (by omega)

theorem family (hg : 0 < γ) (gc : Conjecture γ) (hr : 2*γ+2 ≤ r) (h k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ (P Q V : Type) (_ : Fintype P) (_ : Fintype Q) (_ : Fintype V)
      (B : Block P Q V (len γ r k) (r^k)), Girth (B.masked (fun _ => True)) γ ∧
      card P ≤ m^cost γ h k ∧ card V ≤ m^cost γ h k ∧ m^demand γ h k ≤ card Q ∧
      Nonempty (Track B.ask (Thin.Seed (width γ h k) m) (Thin.Field (width γ h k) m (r+1)) (r+1)) := by
  induction k with
  | zero => rw [show len γ r 0 = γ by simp [len],pow_zero];exact initial hg gc h r
  | succ k ih =>
    filter_upwards [ih,eventually_ge_atTop ((r+2)^(2*width γ h k+2)),
      eventually_ge_atTop ((r+2)*(r*r^k+3))] with m H hs ht
    have hm : 0 < m := lt_of_lt_of_le (by positivity) hs
    obtain ⟨P,Q,V,fp,fq,fv,B,g,cp,cv,cq,⟨F⟩⟩ := H
    let X := Thin.Field (width γ h k) m (r+1)
    let S := Thin.Seed (width γ h k) m
    let W := Product.Node P V X r (r^k)
    have hx : card X ≤ m^(width γ h k+3) := Thin.field_bound hs
    have hr' : 0 < r := by omega
    have hl : 2*γ+2 ≤ r*r^k := hr.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hp : 0 < r*r^k := by omega
    rw [← len_step, pow_succ' r k]
    let C := Product.build B F hp
    refine ⟨X,S × Q,W,inferInstance,inferInstance,inferInstance,C,product_high g F hp hl,
      ?_,node_bound hm ht cp cv hx,?_,?_⟩
    · apply hx.trans
      rw [cost]; exact Nat.pow_le_pow_right hm (by omega)
    · rw [dem_step,pow_add,card_prod]
      apply Nat.mul_le_mul _ cq
      rw [Thin.seed_card]
      exact (Nat.pow_le_pow_right hm (wide γ h k)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [width,two_mul]
      exact Thin.tracks C.ask Finset.univ (fun _ => Finset.mem_univ _) hm hx
        (by rw [Finset.card_univ];exact hx) _
end
end Hierarchy.High
