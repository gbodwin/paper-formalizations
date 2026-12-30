import Hierarchy.PromotionChain
set_option autoImplicit false
namespace Hierarchy.Upper.Promote
open scoped Classical
open Finset
noncomputable section
variable {V : Type} {K R n i : ℕ} {Z : ℝ}

def rate (n R : ℕ) (Z : ℝ) (i : ℕ) :=
  min 1 (quota n R Z (i+1) / quota n R Z i)

theorem qpos (hn : 0 < n) (hz : 0 < Z) (R i : ℕ) : 0 < quota n R Z i := by
  induction i with
  | zero => rw [quota]; positivity
  | succ i ih =>
    have : 0 < factor R i := by unfold factor; split <;> positivity
    rw [quota]
    positivity

theorem rate_ok (hn : 0 < n) (hz : 0 < Z) (R i : ℕ) :
    0 ≤ rate n R Z i ∧ rate n R Z i ≤ 1 :=
  ⟨le_min zero_le_one (div_pos (qpos hn hz _ _) (qpos hn hz _ _)).le,min_le_left _ _⟩

theorem mass_bound (hn : 0 < n) (hz : 0 < Z) (R i : ℕ) :
    0 ≤ density (rate n R Z) i ∧ n * density (rate n R Z) i ≤ quota n R Z i := by
  induction i with
  | zero => simp [density,quota]
  | succ i ih =>
    rw [density,← mul_assoc]
    have a := (rate_ok hn hz R i).1
    refine ⟨mul_nonneg ih.1 a, (mul_le_mul_of_nonneg_right ih.2 a).trans ?_⟩
    exact (le_div_iff₀' (qpos hn hz _ _)).mp (min_le_right _ _)

/-- If the printed rates are admissible, clipping changes no marginal. -/
theorem exact_mass (hn : 0 < n) (hz : 0 < Z)
    (h : ∀ j < i, quota n R Z (j+1) ≤ quota n R Z j) :
    n * density (rate n R Z) i = quota n R Z i := by
  induction i with
  | zero => simp [density,quota]
  | succ i ih =>
    have a := qpos hn hz R i
    rw [density,← mul_assoc,ih (fun j hj => h j (by omega)),rate,
      min_eq_right ((div_le_one a).mpr (h i (by omega)))]
    field_simp

theorem step_budget (hn : 0 < n) (hz : 0 < Z) (R i : ℕ) :
    factor R i * ((1-rate n R Z i)/rate n R Z i) * quota n R Z i ≤ Z := by
  unfold rate
  have a := qpos hn hz R i
  have b := qpos hn hz R (i+1)
  rcases le_total 1 (quota n R Z (i+1) / quota n R Z i) with h|h
  · rw [min_eq_left h]
    simpa using hz.le
  rw [min_eq_right h]
  calc
    _ ≤ (factor R i:ℝ) * (1/(quota n R Z (i+1) / quota n R Z i)) * quota n R Z i := by
      gcongr
      exact sub_le_self _ (by positivity)
    _ = Z := by
      have t : (0:ℝ) < factor R i := by
        have : 0 < factor R i := by unfold factor; split <;> positivity
        positivity
      rw [quota]
      field_simp

variable [Fintype V]
def price (G : Graph V) (K R i : ℕ) (s : History V) : ℕ :=
  factor R i * (if i=K then (pool s i).offDiag.card else
    (pairs G (pool s i) (pool s (i+1))).card)

theorem before_last (G : Graph V) (hn : 0 < Fintype.card V) (hz : 0 < Z) (l : i < K) :
    chain (rate (Fintype.card V) R Z) K (fun s => (price G K R i s:ℝ)) ≤ Z := by
  let n := Fintype.card V
  let p := rate n R Z
  let w : ℝ := factor R i
  let c := (1-p i)/p i
  have hp : 0 < p i := lt_min zero_lt_one (div_pos (qpos hn hz _ _) (qpos hn hz _ _))
  have ok := rate_ok hn hz R
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (ok i).2) hp.le
  have hw : 0 ≤ w := by unfold w; positivity
  cases K with
  | zero => omega
  | succ j =>
    simp only [price,ite_eq_right l.ne,Nat.cast_mul]
    rw [homogeneous p (j+1) w (fun s : History V => ((pairs G (pool s i) (pool s (i+1))).card:ℝ)),
      stable p (show i ≤ j by omega) (fun A B : Finset V => ((pairs G A B).card:ℝ))]
    calc
      _ ≤ w * chain p i (fun s : History V => c * (pool s i).card) := by
        apply mul_le_mul_of_nonneg_left _ hw
        apply compare p ok
        intro s
        dsimp only [c]
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀' hp).mpr (conditional G (pool s i) hp.le (ok i).2)
      _ ≤ Z := by
        rw [homogeneous p i c (fun s : History V => ((pool s i).card:ℝ)),level_mean,← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mass_bound hn hz R i).2 (mul_nonneg hw hc)).trans
          (step_budget hn hz R i)

omit [Fintype V] in
theorem off (A : Finset V) : (A.offDiag.card:ℝ) = factorial A := by
  have l : A.card ≤ A.card*A.card := by nlinarith
  rw [offDiag_card,Nat.cast_sub l,Nat.cast_mul,factorial,sq]

theorem last (G : Graph V) (hn : 0 < Fintype.card V) (hz : 0 < Z)
    (ht : quota (Fintype.card V) R Z (K+1) = 1) :
    chain (rate (Fintype.card V) R Z) K (fun s => (price G K R K s:ℝ)) ≤ Z := by
  let n := Fintype.card V
  let p := rate n R Z
  let d := density p K
  simp only [price,↓reduceIte,Nat.cast_mul,off]
  rw [homogeneous p K _ (fun s : History V => factorial (pool s K)),moment,factorial,card_univ]
  rw [quota,div_eq_iff hz.ne',one_mul] at ht
  have a : 0 ≤ d := (mass_bound hn hz R K).1
  calc
    _ ≤ (factor R K:ℝ)*(d^2*(n:ℝ)^2) := by
      gcongr
      exact sub_le_self _ (by positivity)
    _ = ((n:ℝ)*d)^2 * factor R K := by ring
    _ ≤ quota n R Z K ^2 * factor R K := by
      gcongr
      exact (mass_bound hn hz R K).2
    _ = Z := ht
end
end Hierarchy.Upper.Promote
