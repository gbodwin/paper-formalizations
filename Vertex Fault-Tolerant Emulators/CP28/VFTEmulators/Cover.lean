import VFTEmulators.Sampling

namespace VFTEmulators.Cover
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {S : Finset I}
  {A : Finset (Finset I)} {w : I → ℕ} {t r δ : ℕ}

def hitsAll (A : Finset (Finset I)) (X : Finset I) :=
  ∀ S ∈ A, ∃ x ∈ S, x ∈ X

def zeroes (w : I → ℕ) := univ.filter fun x => w x = 0

def active (w : I → ℕ) := univ.filter fun x => 0 < w x

def pay (w : I → ℕ) (S : Finset I) (δ : ℕ) (x : I) :=
  w x - if x ∈ S then δ else 0

/-- Every step picks one constraint still uncovered by zero residuals. -/
inductive Run (A : Finset (Finset I)) : (I → ℕ) → ℕ → Finset I → Prop
  | done {w : I → ℕ} : hitsAll A (zeroes w) → Run A w 0 (zeroes w)
  | step {w : I → ℕ} {S C : Finset I} {δ t : ℕ} :
      S ∈ A → 0 < δ → (∀ x ∈ S, δ ≤ w x) → (∃ x ∈ S, w x = δ) →
      Run A (pay w S δ) t C → Run A w (t+1) C

theorem shrinking (pos : 0 < δ) (eq : ∃ x ∈ S, w x = δ) :
    (active (pay w S δ)).card < (active w).card := by
  apply card_lt_card
  have sub : active (pay w S δ) ⊆ active w := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (Nat.sub_le ..)⟩
  apply (ssubset_iff_of_subset sub).mpr
  obtain ⟨i,hi,same⟩ := eq
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,pos.trans_eq same.symm⟩,by simp [active,pay,hi,same]⟩

theorem run_exists (nonempty : ∀ S ∈ A, S.Nonempty) (w : I → ℕ) : ∃ t C, Run A w t C := by
  suffices aux : ∀ n, ∀ v : I → ℕ, (active v).card = n → ∃ t C, Run A v t C from aux _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v size
    by_cases h : hitsAll A (zeroes v)
    · exact ⟨_,_,.done h⟩
    unfold hitsAll at h
    push Not at h
    obtain ⟨S,hs,uncovered⟩ := h
    obtain ⟨a,ha,small⟩ := S.exists_min_image v (nonempty S hs)
    have pos : 0 < v a := Nat.pos_of_ne_zero (fun eq =>
      uncovered a ha (mem_filter.mpr ⟨mem_univ _,eq⟩))
    have m : ∃ x ∈ S, v x = v a := ⟨_,ha,rfl⟩
    obtain ⟨t,C,run⟩ := ih _ ((shrinking pos m).trans_eq size) _ rfl
    exact ⟨_,_,.step hs pos small m run⟩

omit [Fintype I] in
theorem sum_pay (h : ∀ x ∈ S, δ ≤ w x) (T : Finset I) :
    ∑ i ∈ T, w i = (∑ i ∈ T, pay w S δ i) + (T ∩ S).card * δ := by
  calc
    _ = ∑ i ∈ T, (pay w S δ i + if i ∈ S then δ else 0) := by
      apply sum_congr rfl
      intro i _
      unfold pay
      by_cases mem : i ∈ S
      · simp [mem,Nat.sub_add_cancel (h i mem)]
      simp [mem]
    _ = _ := by rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,Nat.nsmul_eq_mul]

theorem run_certificate {C : Finset I} (run : Run A w t C) (rank : ∀ S ∈ A, S.card ≤ r) :
    t ≤ (active w).card ∧ hitsAll A C ∧
    ∀ T, hitsAll A T → ∑ x ∈ C, w x ≤ r * ∑ x ∈ T, w x := by
  induction run with
  | @done w h =>
    refine ⟨Nat.zero_le _,h,?_⟩
    intro T _
    rw [sum_eq_zero (s := zeroes w) (f := w) (fun i hi => (mem_filter.mp hi).2)]
    exact Nat.zero_le _
  | @step w S C δ t hs pos le m _ ih =>
    refine ⟨Nat.succ_le_of_lt (ih.1.trans_lt (shrinking pos m)),ih.2.1,?_⟩
    intro T ht
    obtain ⟨x,hx,mem⟩ := ht S hs
    have cover : 1 ≤ (T ∩ S).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨mem,hx⟩⟩
    have cap := (card_le_card (show C ∩ S ⊆ S from inter_subset_right)).trans (rank S hs)
    rw [sum_pay le C,sum_pay le T,mul_add]
    refine Nat.add_le_add (ih.2.2 T ht) ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (cap.trans (Nat.le_mul_of_pos_right _ cover))

end
end VFTEmulators.Cover
