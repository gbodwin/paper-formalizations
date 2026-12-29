import VFTEmulators.Bet
namespace VFTEmulators.Bet
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ} {t : I → ℕ}
  {A : Tape I D → Finset I}

omit [Fintype I] in
theorem compareProds {s : Finset I} {x y : I → ℚ} (h : ∀ j ∈ s, 0 ≤ x j) (k : ∀ j ∈ s, x j ≤ y j) :
    ∏ i ∈ s, x i ≤ ∏ i ∈ s, y i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s no ih =>
    rw [prod_insert no,prod_insert no]
    have a := h i (mem_insert_self ..)
    have b := k i (mem_insert_self ..)
    have g : ∀ j ∈ s, 0 ≤ x j := fun j hj => h j (mem_insert_of_mem hj)
    exact mul_le_mul b (ih g (fun j hj => k j (mem_insert_of_mem hj))) (pn g) (a.trans b)

def pay (x y : ℚ) (a : Fin D) := x + if a.val = 0 then y else 0

theorem avg (hd : 0 < D) (x y : ℚ) :
    ∑ a : Fin D, pay x y a = D * x + y := by
  have iff (a : Fin D) : a.val = 0 ↔ a = ⟨0,hd⟩ := ⟨fun e => Fin.ext e,fun e => by rw [e]⟩
  simp [pay,sum_add_distrib,iff]

def misses (A : Tape I D → Finset I) (r : ℕ) :=
  univ.filter fun c => D*r ≤ (A c).card ∧ ∀ i ∈ A c, (c i).val ≠ 0

theorem low (pred : Predict t A) (hd : 0 < D) (r : ℕ) :
    2^r * (misses A r).card ≤ Fintype.card (Tape I D) := by
  have hp : (0:ℚ) < D := by positivity
  let x := 1 + 1/(D:ℚ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have nn (a : Fin D) : 0 ≤ pay x (-x) a := by
    unfold pay
    split <;> linarith
  have fair : ∑ a : Fin D, pay x (-x) a ≤ D := by
    rw [avg hd]
    have e : (D:ℚ)*x = D+1 := by unfold x; rw [mul_add,mul_one,mul_one_div_cancel hp.ne']
    linarith
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (tail pred hd nn fair r)
  intro c hc
  obtain ⟨_,large,no⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have two : 2 ≤ x^D := by
    apply le_trans _ (one_add_mul_le_pow (a := 1/(D:ℚ)) (by linarith [show 0 ≤ 1/(D:ℚ) by positivity]) D)
    rw [mul_one_div_cancel hp.ne']
    norm_num
  calc
    _ ≤ (x^D)^r := pow_le_pow_left₀ (by norm_num) two _
    _ ≤ x^(A c).card := by rw [← pow_mul]; exact pow_le_pow_right₀ hx large
    _ = _ := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by simp [pay,no i hi]

def hits (A : Tape I D → Finset I) (c : Tape I D) :=
  (A c).filter fun i => (c i).val = 0

theorem high (pred : Predict t A) (hd : 0 < D) (r : ℕ) :
    ∃ B : Finset (Tape I D), 2^r*B.card ≤ Fintype.card (Tape I D) ∧
      ∀ c ∉ B, ∀ b : ℕ, (A c).card ≤ D*b → (hits A c).card ≤ 2*(b+r) := by
  have hp : (0:ℚ) < D := by positivity
  let z : ℚ := 1/(D:ℚ)
  have eq : (D:ℚ)*z = 1 := mul_one_div_cancel hp.ne'
  have zl : 0 ≤ z := by unfold z; positivity
  have zu : z ≤ 1 := by unfold z; exact div_le_one_of_le₀ (by exact_mod_cast hd) hp.le
  let x := 1 - z/2
  have xl : 0 ≤ x := by unfold x; linarith
  have xu : x ≤ 1 := by unfold x; linarith
  have nn (a : Fin D) : 0 ≤ pay x (1/2) a := by unfold pay; split <;> linarith
  have fair : ∑ a : Fin D, pay x (1/2) a ≤ D := by
    rw [avg hd]; unfold x; nlinarith
  refine ⟨_,tail pred hd nn fair r,?_⟩
  intro c hc b size
  by_contra! h
  apply hc
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have half : 1 ≤ 2*x^D := by
    have e := one_add_mul_le_pow (a := -(z/2)) (by linarith) D
    unfold x
    rw [sub_eq_add_neg]
    linarith
  have boost : (2:ℚ)^(b+r) ≤ (3/2:ℚ)^(hits A c).card := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) h.le)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (2:ℚ)^r * (2*x^D)^b := le_mul_of_one_le_right (by positivity) (one_le_pow₀ half)
    _ = (2:ℚ)^(b+r) * x^(D*b) := by rw [mul_pow,pow_add,pow_mul]; ring
    _ ≤ (3/2:ℚ)^(hits A c).card * x^(A c).card :=
      mul_le_mul boost (pow_le_pow_of_le_one xl xu size) (by positivity) (by positivity)
    _ = ∏ i ∈ A c, ((if (c i).val = 0 then (3/2:ℚ) else 1)*x) := by
      rw [prod_mul_distrib,← prod_filter,prod_const,prod_const]; rfl
    _ ≤ _ := by
      apply compareProds (fun i _ => mul_nonneg (by split <;> norm_num) xl)
      intro i _
      unfold pay
      split <;> linarith

end
end VFTEmulators.Bet
