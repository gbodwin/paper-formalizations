import Hierarchy.HopBuild
import Hierarchy.HopLayer
import Hierarchy.Counts
set_option autoImplicit false
namespace Hierarchy.Hop
open Fintype Geometry
open scoped Classical
variable {r h m k : ℕ}

def distance (r k : ℕ) := (k*(r+1)+r)*r^k

theorem distance_succ (r k : ℕ) :
    Outer.dist (distance r k) (r^(k+1)) r = distance r (k+1) := by
  unfold distance Outer.dist; ring

theorem base_card (hr : 2 ≤ r)
    (hs : (r+2)^overhead (2*h+3) 0 ≤ m) :
    m ≤ card (Geometry.Field h m r) ∧ card (Geometry.Field h m r) ≤ m^(2*h+3) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  refine ⟨field_ge _ _ _,?_⟩
  have h' : (j+2)^overhead h 0 ≤ m := by
    apply le_trans _ hs
    apply le_trans (Nat.pow_le_pow_left (show j+2 ≤ j+1+2 by omega) _)
    apply Nat.pow_le_pow_right (by omega)
    simp only [overhead,digits]
    omega
  have ha := field_le (h := h) (k := 0) h'
  rw [digits] at ha
  rw [Nat.succ_eq_add_one]
  exact ha

theorem family (_hh : 0 < h) (hr : 2 ≤ r) (hs : (r+2)^overhead (2*h+3) k ≤ m) :
    ∃ (P Q V : Type) (_ : Fintype P) (_ : Fintype Q) (_ : Fintype V),
      Nonempty (Net P Q V (distance r k) (r^(k+1)) r (2^k)) ∧
      card P ≤ m^digits (2*h+3) k ∧ m ≤ card V ∧ card V ≤ m^cost (2*h+3) k ∧
      m^demand (2*h) k ≤ card Q := by
  have hm : r+2 ≤ m :=
    (Nat.le_self_pow (show overhead (2*h+3) k ≠ 0 by unfold overhead; omega) (r+2)).trans hs
  have hm' : 0 < m := by omega
  induction k with
  | zero =>
    let X := Geometry.Field h m r
    let A := Label h m
    let S := Seed h m
    let V := Layer.Node X r
    have h1 : card V = (r+1)*card X := card_prod _ _ |>.trans (by rw [card_fin])
    have h2 : card (Layer.Pair S A) = m^(2*h)*m^2 * (m^h)^2 := by
      unfold Layer.Pair; rw [card_prod,seed_card]
      simp [A,Label]
    obtain ⟨hl,hu⟩ := base_card hr hs
    refine ⟨X,Layer.Pair S A,V,inferInstance,inferInstance,inferInstance,?_,hu,?_,?_,?_⟩
    · simp only [distance,zero_mul,zero_add,pow_zero,mul_one,pow_one]
      exact ⟨Layer.base (frame (Function.Embedding.refl A) r hm') hr⟩
    · rw [h1]; exact hl.trans (Nat.le_mul_of_pos_left _ (by omega))
    · rw [h1]
      apply le_trans (Nat.mul_le_mul (show r+1 ≤ m by omega) hu)
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hm' (by simp [cost])
    · rw [h2,← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right hm' (by simp [demand]; omega)
  | succ k ih =>
    have hs' : (r+2)^overhead (2*h+3) k ≤ m := by
      apply le_trans _ hs; apply Nat.pow_le_pow_right (by omega)
      unfold overhead; rw [digits]; omega
    obtain ⟨P,Q,V,fp,fq,fv,⟨B⟩,hp,lo,hv,hq⟩ := ih hs'
    let g := digits (2*h+3) k
    let X := Geometry.Field g m (r+1)
    let S := Seed g m
    have hx : card X ≤ m^(2*g+3) := field_le hs'
    obtain ⟨enc⟩ : Nonempty (P ↪ Label g m) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Label,g] using hp)
    let F := frame enc (r+1) hm'
    let _ : Inhabited S := ⟨(fun _ => ⟨0,hm'⟩,⟨0,by positivity⟩)⟩
    let _ : Inhabited V := ⟨Classical.choice (card_pos_iff.mp (hm'.trans_le lo))⟩
    have he : card (Product.Stage X V r) = (r+2)*(card X*(card V+1)) := by
      simp [Product.Stage]
    refine ⟨X,S × Q,Product.Stage X V r,inferInstance,inferInstance,inferInstance,
      ?_,hx,?_,?_,?_⟩
    · rw [← distance_succ,pow_succ' r (k+1),pow_succ' 2]
      exact ⟨Outer.build B F (by omega) (by positivity) (by positivity)⟩
    · rw [he]
      exact (field_ge g m r).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_left _ (by omega)))
    · have e := node_le hm' hs' hp hv hx
      rw [node_card] at e
      rw [he]; exact (Nat.le_add_right _ _).trans e
    · rw [card_prod,seed_card]
      have he' : demand (2*h) (k+1) = demand (2*h) k + demand (2*h) k := by
        unfold demand; ring
      have hg : demand (2*h) k ≤ 2*g := by
        unfold demand g
        rw [pow_succ',Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by omega)).trans (digits_ge _ _))
      rw [he',pow_add]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right hm' hg).trans
        (Nat.le_mul_of_pos_right _ (by positivity))) hq
end Hierarchy.Hop
