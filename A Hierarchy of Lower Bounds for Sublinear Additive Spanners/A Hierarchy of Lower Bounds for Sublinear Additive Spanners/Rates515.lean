import Remark514
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset Fintype
open scoped Classical
noncomputable section
namespace Rates515
variable {V : Type} {n γ w K i : ℕ} {a : ℝ}

/-- Chain index one is V₂. The independent V₁ draw is accounted separately. -/
def prob (n γ w : ℕ) (a : ℝ) (i : ℕ) :=
  if i = 0 then 1/a^(2*γ+1) else min 1 (target n γ w a (i+1)/target n γ w a i)

theorem tpos (hn : 0 < n) (hw : 0 < w) (ha : 1 < a) (γ i : ℕ) :
    0 < target n γ w a i := by
  have : 0 < a := by linarith
  unfold target
  positivity

theorem legal (hn : 0 < n) (hw : 0 < w) (ha : 1 < a) (γ i : ℕ) :
    0 < prob n γ w a i ∧ prob n γ w a i ≤ 1 := by
  unfold prob
  split
  · have : 0 < a := by linarith
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ ha.le)⟩
  · exact ⟨lt_min zero_lt_one (div_pos (tpos hn hw ha _ _) (tpos hn hw ha _ _)),min_le_left _ _⟩

theorem massBound (hn : 0 < n) (hw : 0 < w) (ha : 1 < a) (γ : ℕ) (hi : 1 ≤ i) :
    0 ≤ density (prob n γ w a) i ∧ n * density (prob n γ w a) i ≤ target n γ w a i := by
  induction i,hi using Nat.le_induction with
  | base =>
    have h := (legal hn hw ha γ 0).1.le
    rw [density,density,one_mul]
    refine ⟨h,?_⟩
    have e : den γ 1 = 2*γ+1 := by norm_num [den];omega
    simp [prob,target,e,numerator,div_eq_mul_inv]
  | succ j hj ih =>
    rw [density,← mul_assoc]
    have h := (legal hn hw ha γ j).1.le
    refine ⟨mul_nonneg ih.1 h, (mul_le_mul_of_nonneg_right ih.2 h).trans ?_⟩
    rw [prob,ite_eq_right (by omega)]
    exact (le_div_iff₀' (tpos hn hw ha _ _)).mp (min_le_right _ _)

theorem stepBill (hn : 0 < n) (hw : 0 < w) (ha : 1 < a) (γ : ℕ) (hi : 1 ≤ i) :
    (w:ℝ)^(i+1) * ((1-prob n γ w a i)/prob n γ w a i) * target n γ w a i ≤ n*a := by
  have hp : 0 < a := by linarith
  have c := tpos hn hw ha γ i
  have d := tpos hn hw ha γ (i+1)
  unfold prob
  rw [ite_eq_right (by omega)]
  rcases le_total 1 (target n γ w a (i+1)/target n γ w a i) with h|h
  · rw [min_eq_left h]
    simp
    positivity
  rw [min_eq_right h]
  calc
    _ ≤ (w:ℝ)^(i+1)*(1/(target n γ w a (i+1)/target n γ w a i))*target n γ w a i := by
      gcongr
      exact sub_le_self _ (by positivity)
    _ = _ := by
      rw [target_step hn hp,Upper.weight,ite_eq_right (by omega),Nat.cast_pow]
      field_simp

variable [Fintype V]
def charge (G : Graph V) (K w i : ℕ) (s : History V) : ℕ :=
  w^(i+1) * (if i=K then (pool s i).offDiag.card else
    (pairs G (pool s i) (pool s (i+1))).card)

theorem per (G : Graph V) (hn : 0 < card V) (hw : 0 < w) (ha : 1 < a) (γ : ℕ)
    (hi : 1 ≤ i) (hk : i < K) :
    chain (prob (card V) γ w a) K (fun s => (charge G K w i s:ℝ)) ≤ card V*a := by
  let n := card V
  let p := prob n γ w a
  let c := (1-p i)/p i
  have hp : 0 < p i := (legal hn hw ha γ i).1
  have ok : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j =>
    ⟨(legal hn hw ha γ j).1.le,(legal hn hw ha γ j).2⟩
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (ok i).2) hp.le
  cases K with
  | zero => omega
  | succ j =>
    simp only [charge,ite_eq_right hk.ne,Nat.cast_mul,Nat.cast_pow]
    rw [homogeneous p (j+1) _ (fun s : History V => ((pairs G (pool s i) (pool s (i+1))).card:ℝ)),
      stable p (show i ≤ j by omega) (fun A B : Finset V => ((pairs G A B).card:ℝ))]
    calc
      _ ≤ (w:ℝ)^(i+1) * chain p i (fun s : History V => c * (pool s i).card) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply compare p ok
        intro s
        dsimp only [c]
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀' hp).mpr (conditional G (pool s i) hp.le (ok i).2)
      _ ≤ _ := by
        rw [homogeneous p i c (fun s : History V => ((pool s i).card:ℝ)),level_mean,← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (massBound hn hw ha γ hi).2
          (mul_nonneg (by positivity) hc)).trans (stepBill hn hw ha γ hi)

theorem endBill (G : Graph V) (hn : 0 < card V) (hw : 0 < w) (ha : 1 < a)
    (hk : 1 ≤ K) (ht : target (card V) γ w a (K+1) = 1) :
    chain (prob (card V) γ w a) K (fun s => (charge G K w K s:ℝ)) ≤ card V*a := by
  let p := prob (card V) γ w a
  have hp : 0 < a := by linarith
  simp only [charge,↓reduceIte,Nat.cast_mul,Nat.cast_pow,off]
  rw [homogeneous p K _ (fun s : History V => factorial (pool s K)),moment,factorial,card_univ]
  rw [target_step hn hp,Upper.weight,ite_eq_right (by omega),Nat.cast_pow,
      div_eq_iff (by positivity),one_mul] at ht
  have m := massBound hn hw ha γ hk
  calc
    _ ≤ (w:ℝ)^(K+1)*(density p K^2*(card V:ℝ)^2) := by
      gcongr
      exact sub_le_self _ (by positivity)
    _ = ((card V:ℝ)*density p K)^2 * (w:ℝ)^(K+1) := by ring
    _ ≤ target (card V) γ w a K ^2 * (w:ℝ)^(K+1) := by
      have : 0 ≤ density p K := m.1
      gcongr
      exact m.2
    _ = _ := ht
end Rates515
end
