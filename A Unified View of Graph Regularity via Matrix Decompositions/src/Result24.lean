import Distance24
noncomputable section
open scoped Classical
open Finset Greedy
namespace Walsh
variable {I : Type} [Fintype I] (C : Cube I)

open Wrap
variable {J' : Type} [Fintype J'] {k : ℕ} [Nonempty I]

include C in
theorem required (B : J' → Box (Pt I) (Pt I)) (hb : value B = Function.uncurry Y)
    {c : Finset J' → Fin k} (hc : Proper (signatures B) c) :
    2^Fintype.card I ≤ 2*k*Fintype.card J'*2^k := by
  simpa only [Fintype.card_fun,Fintype.card_bool] using force_color (separate C) B hb hc

theorem growth (u : ℕ) (hu : 10 ≤ u) : u^3 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ 2]
    have h : 3*u^2+3*u+1 ≤ u^3 := by
      nlinarith [Nat.mul_le_mul_right (u^2) hu]
    nlinarith

include C in
theorem many (u b : ℕ) (hu : 10 ≤ u) (hu' : 4*b < u) (hm : Fintype.card I = 2*u)
    (B : J' → Box (Pt I) (Pt I)) (hb : value B = Function.uncurry Y)
    (hj : Fintype.card J' ≤ b*Fintype.card I) :
    (∀ c : Finset J' → Fin u, ¬Proper (signatures B) c) ∧ u*(u+1) ≤ Wrap.edges (signatures B) := by
  have h : 2*u*Fintype.card J'*2^u < 2^Fintype.card I := by
    rw [hm,two_mul u,pow_add]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    rw [hm] at hj
    calc
      _ ≤ (u+u)*(b*(2*u)) := Nat.mul_le_mul_left _ hj
      _ = 4*b*u^2 := by ring
      _ < u*u^2 := Nat.mul_lt_mul_of_pos_right hu' (by have : 0 < u := by omega
                                                       positivity)
      _ = u^3 := by ring
      _ ≤ _ := growth u hu
  refine ⟨fun _ hc => h.not_ge (required C B hb hc),force_edges (separate C) B hb (by omega : 0 < u) ?_⟩
  simpa only [Fintype.card_fun,Fintype.card_bool] using h

theorem obstruction (b L : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C : Cube I) (j : I) (u : ℕ),
      j ≠ C.z ∧ 2 ≤ (Fintype.card I:ℝ) ∧ L < u ∧ Fintype.card I = 2*u ∧
      ∀ (J' : Type) (_ : Fintype J') (B : J' → Box (Pt I) (Pt I)),
        value B = Function.uncurry Y → Fintype.card J' ≤ b*N I →
        (∀ c : Finset J' → Fin u, ¬Proper (signatures B) c) ∧
          u*(u+1) ≤ Wrap.edges (signatures B) := by
  let d := L+12*b+10
  let u := 2^d
  have hd : d < u := Nat.lt_two_pow_self
  obtain ⟨T,inst,ne,ht,⟨D⟩⟩ := cubes d
  have hm : Fintype.card T = 2*u := by rw [ht,pow_succ,mul_comm]
  have hn : 2 ≤ Fintype.card T := by omega
  have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨j,hj⟩ := exists_ne D.z
  refine ⟨T,inst,ne,D,j,u,hj,by exact_mod_cast hn,by unfold d at hd;omega,hm,?_⟩
  intro K fk B hb hk
  apply many D u (3*b) (by unfold d at hd;omega) (by unfold d at hd;omega) hm B hb
  rw [mul_comm 3,mul_assoc]
  exact hk.trans (Nat.mul_le_mul_left b (by unfold N;omega))
end Walsh
