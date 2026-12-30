import Hierarchy.Stretch
set_option autoImplicit false
namespace Hierarchy.Upper
variable {γ ℓ : ℕ}

abbrev incl (ℓ γ i : ℕ) := incomplete ℓ γ (2*γ) i
abbrev comp (ℓ γ i : ℕ) := complete ℓ γ (2*γ) i

theorem small_two (hg : 0 < γ) (i : ℕ) :
    incl 2 γ i + 2^(i+1) ≤ 2*γ*3^(i+1) ∧ comp 2 γ i ≤ 4*γ*3^(i+1) := by
  induction i with
  | zero => simp [incl,comp,incomplete,complete]; omega
  | succ i ih =>
    unfold incl comp at *
    rw [incomplete,complete,pow_succ 2 (i+1),pow_succ 3 (i+1)]
    rcases i with _|i
    · norm_num [margin,extra,incomplete,complete];omega
    simp only [margin,extra,Nat.succ.injEq,Nat.succ_ne_zero,↓reduceIte]
    rw [max_le_iff]
    constructor
    · linarith [ih.1]
    · constructor <;> norm_num <;> linarith [ih.1, ih.2,Nat.zero_le (2^(i+1+1))]

theorem small_three (hg : 0 < γ) (i : ℕ) :
    incl 3 γ i ≤ (i+2)*γ*3^i ∧ comp 3 γ i ≤ 4*(i+2)*γ*3^i := by
  induction i with
  | zero => simp [incl,comp,incomplete,complete];omega
  | succ i ih =>
    unfold incl comp at *
    rw [incomplete,complete,pow_succ]
    rcases i with _|i
    · norm_num [margin,extra,incomplete,complete];omega
    simp only [margin,extra,Nat.succ.injEq,Nat.succ_ne_zero,↓reduceIte]
    have h := Nat.mul_le_mul_right (3^(i+1)) hg
    rw [max_le_iff]
    constructor
    · linarith [ih.1]
    · constructor <;> norm_num <;> linarith [ih.1, ih.2,Nat.zero_le (γ*3^(i+1))]

theorem inc_bound (hg : 0 < γ) (hl : 4 ≤ ℓ) (i : ℕ) :
    (ℓ-3)*incl ℓ γ i ≤ (ℓ+2)*γ*ℓ^i := by
  induction i with
  | zero =>
    simp only [incl,incomplete,pow_zero,mul_one]
    exact Nat.mul_le_mul_right _ (by omega)
  | succ i ih =>
    unfold incl at *
    rw [incomplete,pow_succ]
    have he : ℓ-3+3 = ℓ := by omega
    have h1 := Nat.mul_le_mul_right (ℓ^i*ℓ) (show ℓ-3 ≤ (ℓ-3)*γ from
      Nat.le_mul_of_pos_right _ hg)
    have h2 := congrArg (fun t => t*γ*ℓ^i*ℓ) he
    have h3 := congrArg (fun t => t*γ*ℓ^i) he
    rcases i with _|i
    · simp only [pow_zero,mul_one,incomplete,margin,↓reduceIte] at *
      linarith
    · simp only [margin,Nat.succ.injEq,Nat.succ_ne_zero,↓reduceIte]
      linarith [Nat.mul_le_mul_right (γ*ℓ^(i+1)) hl, Nat.zero_le (γ*ℓ^(i+1))]

theorem comp_bound (hg : 0 < γ) (hl : 4 ≤ ℓ) (i : ℕ) :
    (ℓ-3)*comp ℓ γ i ≤ 4*(ℓ+2)*γ*ℓ^i ∧
    ℓ*(ℓ-3)*comp ℓ γ i ≤ (4*i+2)*(ℓ+2)*γ*ℓ^i := by
  induction i with
  | zero => simp [comp,complete]
  | succ i ih =>
    have hi := inc_bound hg hl i
    have h1 := Nat.mul_le_mul_left ℓ ih.1
    have h2 := Nat.mul_le_mul_left (ℓ-1) ih.1
    have h3 := Nat.mul_le_mul_left ℓ ih.2
    have h4 := Nat.mul_le_mul_left ℓ hi
    have he : ℓ-1+1 = ℓ := by omega
    have h5 := congrArg (fun t => 4*(ℓ+2)*γ*ℓ^i*t) he
    have h6 := Nat.mul_le_mul_right (ℓ*(ℓ-3)*comp ℓ γ i) (show ℓ-1 ≤ ℓ by omega)
    unfold comp incl at *
    rw [complete,pow_succ]
    rcases i with _|i
    · simp [extra,complete,incomplete]
      have ht := Nat.mul_le_mul_right γ (show 6*(ℓ-3) ≤ 4*(ℓ+2)*ℓ by nlinarith only [hl,Nat.sub_le ℓ 3])
      have hu := Nat.mul_le_mul_right (γ*ℓ) (show ℓ-3 ≤ ℓ+2 by omega)
      constructor <;> linarith
    · simp only [extra,Nat.succ.injEq,Nat.succ_ne_zero,↓reduceIte,add_zero]
      rcases max_choice (ℓ * complete ℓ γ (2*γ) (i+1))
        ((ℓ-1)*complete ℓ γ (2*γ) (i+1)+4*incomplete ℓ γ (2*γ) (i+1)) with h|h <;>
        rw [h] <;> constructor <;> linarith [Nat.zero_le ((ℓ+2)*γ*ℓ^(i+1)*ℓ)]
end Hierarchy.Upper
