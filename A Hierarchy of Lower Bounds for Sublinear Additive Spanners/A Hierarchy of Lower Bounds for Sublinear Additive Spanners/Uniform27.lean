import AllOrders27
import Accuracy211
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype Filter
theorem anyAlphabet (hl : 2≤l) (k : ℕ) {ξ : ℕ → ℝ}
    (mono : Monotone ξ) (slow : Source.Slow ξ)
    (letters : ∀ᶠ s : ℕ in atTop, ∃ F : Alphabet l, F.modulus=s ∧ (s:ℝ)≤card (Label F)*ξ s)
    {δ : ℝ} (e : 0<δ) :
    ∀ᶠ p : ℕ in atTop, ∀ D : ℝ, ξ (Nat.sqrt p)≤D → ∃ q, Rounded l k p q D (1+δ) := by
  induction k with
  | zero =>
    exact Eventually.of_forall (fun p _ _ => ⟨p*p,by rw [Rounded]⟩)
  | succ k ih =>
    obtain ⟨M,H⟩ := eventually_atTop.mp ih
    have u : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.2 (fun s =>
      (eventually_ge_atTop (s*s)).mono (fun _ => Nat.le_sqrt.mpr))
    obtain ⟨J,hJ⟩ := exists_nat_gt (2/δ)
    filter_upwards [u.eventually letters,u.eventually (slow (1/2) (by norm_num)),
      u.eventually (eventually_ge_atTop (M*M+J+1))] with p h s g
    let a := Nat.sqrt p
    obtain ⟨F,f,x⟩ := h
    have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<a by unfold a;omega)
    have t : M ≤ card (Label F) := by
      have top := x.trans (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _))
      rw [← Real.sqrt_eq_rpow] at top
      have b := Real.sq_sqrt ha.le
      have v : (M:ℝ)≤√(a:ℝ) := by
        have y : (M:ℝ)*M≤a := by exact_mod_cast (show M*M≤a by unfold a;omega)
        nlinarith [Real.sqrt_nonneg (a:ℝ)]
      have z : √(a:ℝ)≤card (Label F) := by
        apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 ha)
        rw [← sq,b];exact top
      exact_mod_cast v.trans z
    have z : Nat.sqrt (card (Label F))≤a := (Nat.sqrt_le_self _).trans
      (by have b := (letterBound F hl).trans f.le;unfold a;omega)
    intro D b
    obtain ⟨q,w⟩ := H _ t D ((mono z).trans b)
    refine ⟨F.modulus^2*q,?_⟩
    rw [Rounded]
    refine ⟨F,q,f,rfl,?_,?_,w⟩
    · exact (Nat.cast_le.mpr f.le).trans (x.trans (mul_le_mul_of_nonneg_left b (by positivity)))
    apply le_trans _ (le_of_eq (congrArg (fun s : ℕ => (s:ℝ)^2*(1+δ)) f.symm))
    have j : (J:ℝ)≤a := by exact_mod_cast (show J≤a by unfold a;omega)
    have d := (div_lt_iff₀ e).mp (hJ.trans_le j)
    have y : p≤a^2+2*a := by
      have h : p < (a+1)*(a+1) := Nat.lt_succ_sqrt p
      nlinarith
    have c : (p:ℝ)≤(a:ℝ)^2+2*a := by exact_mod_cast y
    change (p:ℝ)≤(a:ℝ)^2*(1+δ)
    nlinarith [mul_lt_mul_of_pos_left d ha]

end Tower
end
