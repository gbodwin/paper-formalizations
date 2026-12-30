import Hierarchy.Counts

/-! Actual graphs, for every depth, with simultaneous control on ports,
vertices, the number of independently removable queries, distance and gap. -/
set_option autoImplicit false
namespace Hierarchy
open Geometry Fintype
variable {h m r k : ℕ}

theorem family (hh : 0 < h) (hr : 0 < r) (hs : (r+2)^overhead h k ≤ m) :
    ∃ (P Q V : Type) (_ : Fintype P) (_ : Fintype Q) (_ : Fintype V),
      Nonempty (Block P Q V (length r k) (r^k)) ∧ card P ≤ m^digits h k ∧
      m ≤ card V ∧ card V ≤ m^cost h k ∧ m^demand h k ≤ card Q := by
  have hm : 2 ≤ m := by
    have e := Nat.le_self_pow (show overhead h k ≠ 0 by unfold overhead; omega) (r+2)
    omega
  have hm' : 0 < m := by omega
  induction k with
  | zero =>
    let P := Label h m
    have hp : card P = m^h := by simp [P, Label]
    refine ⟨P, P × P, Bool × P, inferInstance, inferInstance, inferInstance,
      ?_, by simp [hp, digits], ?_, ?_, ?_⟩
    · simp only [length, zero_mul, zero_add, pow_zero, mul_one]
      exact ⟨Block.clique P⟩
    · rw [card_prod, card_bool, hp]
      have := Nat.le_self_pow (Nat.ne_of_gt hh) m
      omega
    · rw [card_prod, card_bool, hp]
      have e : cost h 0 = h+3 := by simp [cost]
      rw [e, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (hm.trans (Nat.le_self_pow (by decide : 3 ≠ 0) m))
    · rw [card_prod,hp,← pow_add,show demand h 0 = h+h by simp [demand, two_mul]]
  | succ k ih =>
    have hs' : (r+2)^overhead h k ≤ m := by
      apply le_trans _ hs; apply Nat.pow_le_pow_right (by omega)
      unfold overhead; rw [digits]; omega
    obtain ⟨P,Q,V,fp,fq,fv,⟨B⟩,hp,_,hv,hq⟩ := ih hs'
    let X := Geometry.Field (digits h k) m (r+1)
    let S := Seed (digits h k) m
    let W := Product.Node P V X r (r^k)
    have hx : card X ≤ m^(2*digits h k+3) := field_le hs'
    obtain ⟨enc⟩ : Nonempty (P ↪ Label (digits h k) m) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Label] using hp)
    let F := frame enc (r+1) hm'
    refine ⟨X, S × Q, W, inferInstance, inferInstance, inferInstance, ?_,
      by rw [digits]; exact hx, ?_, node_le hm' hs' hp hv hx, ?_⟩
    · rw [← length_step, pow_succ' r k]
      exact ⟨Product.build B (F.track B.ask) (by positivity)⟩
    · rw [node_card]
      apply le_trans (field_ge (digits h k) m r)
      apply le_trans _ (Nat.le_add_right _ _)
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    · rw [card_prod, seed_card]
      have he : demand h (k+1) = demand h k + demand h k := by unfold demand; ring
      have he' : demand h k ≤ 2*digits h k := by
        unfold demand
        rw [pow_succ']
        exact (Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ (digits_ge h k))
      rw [he, pow_add]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right hm' he').trans
        (Nat.le_mul_of_pos_right _ (by positivity))) hq
end Hierarchy
