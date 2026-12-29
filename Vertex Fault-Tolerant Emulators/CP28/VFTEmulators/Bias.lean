import VFTEmulators.Law
namespace VFTEmulators.Law
open Finset Bet
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ} {t : I → ℕ}
  {A : Bet.Tape I 4 → Finset I}

omit [Fintype I] in
theorem compareProds {s : Finset I} {x y : I → ℝ} (h : ∀ j ∈ s, 0 ≤ x j) (k : ∀ j ∈ s, x j ≤ y j) :
    ∏ i ∈ s, x i ≤ ∏ i ∈ s, y i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s no ih =>
    rw [prod_insert no,prod_insert no]
    have a := h i (mem_insert_self ..)
    have b := k i (mem_insert_self ..)
    have g : ∀ j ∈ s, 0 ≤ x j := fun j hj => h j (mem_insert_of_mem hj)
    exact mul_le_mul b (ih g (fun j hj => k j (mem_insert_of_mem hj))) (posProd g) (a.trans b)


def coin (p : ℝ) (lo : 0 ≤ p) (up : p ≤ 1) : Coin 4 where
  p a := if a.val = 0 then p else if a.val = 1 then 1-p else 0
  nn a := by split; exact lo; split <;> linarith
  total := by
    have h (a : Fin 4) : (if a.val = 0 then p else if a.val = 1 then 1-p else 0) =
        (if a = 0 then p else 0) + (if a = 1 then 1-p else 0) := by
      have eq : a.val = 0 ↔ a = 0 := ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩
      have eq' : a.val = 1 ↔ a = 1 := ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩
      by_cases t : a = 0
      · subst a; norm_num
      simp [eq,eq',t]
    simp_rw [h]
    simp [sum_add_distrib]

variable (μ : Coin 4)

def pay (x y : ℝ) (a : Fin 4) := x + if a.val = 0 then y else 0

theorem avg (x y : ℝ) :
    ∑ a, μ.p a * pay x y a = x + μ.p 0 * y := by
  have iff (a : Fin 4) : a.val = 0 ↔ a = 0 := ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩
  simp [pay,mul_add,sum_add_distrib,iff,← sum_mul,μ.total,mul_ite]

omit [DecidableEq I] in
theorem mono {S T : Finset (Bet.Tape I 4)} (h : S ⊆ T) : prob μ S ≤ prob μ T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => wp ..

def misses (D : ℕ) (A : Bet.Tape I 4 → Finset I) (r : ℕ) :=
  univ.filter fun c => D*r ≤ (A c).card ∧ ∀ i ∈ A c, (c i).val ≠ 0

theorem low (pred : Predict t A) (hd : 0 < D) (hp0 : 1/(D:ℝ) ≤ μ.p 0) (r : ℕ) :
    2^r * prob μ (misses D A r) ≤ 1 := by
  have hp : (0:ℝ) < D := by positivity
  let x := 1 + 1/(D:ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have nn (a : Fin 4) : 0 ≤ pay x (-x) a := by
    unfold pay
    split <;> linarith
  have fair : ∑ a, μ.p a * pay x (-x) a ≤ 1 := by
    rw [avg μ]
    have mul := mul_le_mul_of_nonneg_right hp0 (zero_le_one.trans hx)
    have le : 1/(D:ℝ) ≤ 1/(D:ℝ)*x := le_mul_of_one_le_right (by positivity) hx
    unfold x at *
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left (mono μ ?_) (by positivity)) (tail μ pred nn fair r)
  intro c hc
  obtain ⟨_,large,no⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have two : 2 ≤ x^D := by
    apply le_trans _ (one_add_mul_le_pow (a := 1/(D:ℝ)) (by linarith [show 0 ≤ 1/(D:ℝ) by positivity]) D)
    rw [mul_one_div_cancel hp.ne']
    norm_num
  calc
    _ ≤ (x^D)^r := pow_le_pow_left₀ (by norm_num) two _
    _ ≤ x^(A c).card := by rw [← pow_mul]; exact pow_le_pow_right₀ hx large
    _ = _ := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by simp [pay,no i hi]

theorem high (pred : Predict t A) (hd : 0 < D) (upper : μ.p 0 ≤ 4/(D:ℝ)) (r : ℕ) :
    ∃ B : Finset (Bet.Tape I 4), 2^r*prob μ B ≤ 1 ∧
      ∀ c ∉ B, ∀ b : ℕ, (A c).card ≤ D*b → (Bet.hits A c).card ≤ 8*(b+r) := by
  have hp : (0:ℝ) < D := by positivity
  let z : ℝ := 1/(D:ℝ)
  have eq : (D:ℝ)*z = 1 := mul_one_div_cancel hp.ne'
  have zl : 0 ≤ z := by unfold z; positivity
  have zu : z ≤ 1 := by unfold z; exact div_le_one_of_le₀ (by exact_mod_cast hd) hp.le
  let x := 1 - z/2
  have xl : 0 ≤ x := by unfold x; linarith
  have xu : x ≤ 1 := by unfold x; linarith
  have nn (a : Fin 4) : 0 ≤ pay x (1/8) a := by unfold pay; split <;> linarith
  have fair : ∑ a, μ.p a * pay x (1/8) a ≤ 1 := by
    rw [avg μ]; unfold x z; rw [div_eq_mul_inv] at upper; rw [one_div]; linarith
  refine ⟨_,tail μ pred nn fair r,?_⟩
  intro c hc b size
  by_contra! h
  apply hc
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have half : 1 ≤ 2*x^D := by
    have e := one_add_mul_le_pow (a := -(z/2)) (by linarith) D
    unfold x
    rw [sub_eq_add_neg]
    linarith
  have boost : (2:ℝ)^(b+r) ≤ (9/8:ℝ)^(Bet.hits A c).card := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) h.le)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (2:ℝ)^r * (2*x^D)^b := le_mul_of_one_le_right (by positivity) (one_le_pow₀ half)
    _ = (2:ℝ)^(b+r) * x^(D*b) := by rw [mul_pow,pow_add,pow_mul]; ring
    _ ≤ (9/8:ℝ)^(Bet.hits A c).card * x^(A c).card :=
      mul_le_mul boost (pow_le_pow_of_le_one xl xu size) (by positivity) (by positivity)
    _ = ∏ i ∈ A c, ((if (c i).val = 0 then (9/8:ℝ) else 1)*x) := by
      rw [prod_mul_distrib,← prod_filter,prod_const,prod_const]; rfl
    _ ≤ _ := by
      apply compareProds (fun i _ => mul_nonneg (by split <;> norm_num) xl)
      intro i _
      unfold pay
      split <;> linarith

end
end VFTEmulators.Law

namespace VFTEmulators.Law
open Finset
variable {I J : Type} [Fintype I] [DecidableEq I] {μ : Coin 4} {r : ℕ}

omit [DecidableEq I] in
theorem prob_add (μ : Coin 4) (A B : Finset (Bet.Tape I 4)) :
    prob μ (A ∪ B) ≤ prob μ A + prob μ B := by
  have s : prob μ (A ∪ B) + prob μ (A ∩ B) = prob μ A + prob μ B := sum_union_inter
  apply le_trans _ s.le; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => wp μ _)

omit [DecidableEq I] in
theorem collect (S : Finset J) (g : J → Finset (Bet.Tape I 4)) {k : ℕ}
    (card : S.card ≤ 2^k) (h : ∀ j, 2^(k+r)*prob μ (g j) ≤ 1) :
    2^r*prob μ (S.biUnion g) ≤ 1 := by
  classical
  have le : prob μ (S.biUnion g) ≤ ∑ j ∈ S, prob μ (g j) := by
    clear card
    induction S using Finset.induction_on with
    | empty => simp [prob]
    | @insert j S ne ih =>
      rw [biUnion_insert,sum_insert ne]
      exact (prob_add ..).trans (add_le_add le_rfl ih)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
  rw [← mul_assoc,← pow_add,mul_one]
  apply (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^(k+r))).trans
  rw [mul_sum]
  have b := sum_le_sum (s := S) (fun j _ => h j)
  simp only [sum_const,nsmul_eq_mul,mul_one] at b
  exact b.trans (by exact_mod_cast card)

end VFTEmulators.Law
