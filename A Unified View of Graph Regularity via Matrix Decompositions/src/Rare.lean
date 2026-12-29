import CPPotential
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic
open Learn Appendix
variable {V : Type} [Fintype V] [Nonempty V]

def H (κ : ℕ) : ℕ := 2*(8*κ+1)
def L (κ : ℕ) : ℕ := 64 * (H κ)^2
def rare (p e : V → ℝ) (l : ℝ) (i : V) := decide (l * e i < p i)
def apart (S : V → Bool) (C : Cut V) :=
  ∀ p, inside C p → S p.1 = false ∧ S p.2 = false
def whole (V : Type) : Cut V := (fun _ => true,fun _ => true)

theorem small_block {d z : V → ℝ} (hz : Prob z) {A : Mat V} {τ B : ℝ}
    {s l : ℕ} (hs : 0 < s) (hl : 0 < l) (h : Pseudo A d s B)
    (hb : B ≤ Real.sqrt s * τ / 2)
    {Q : Mat V → Cut V} (ht : 0 < τ) (bad : ¬passed A τ Q (4*l^2*s) z) :
    let M := had A (trial A τ Q z (4*l^2*s)).F
    0 < total M ∧ ∀ C, apart (rare (normed d) (weights z) l) C →
      2*|rect M C| ≤ total M := by
  let r := 4*l^2*s
  let F := (trial A τ Q z r).F
  have pos : 0 < total (had A F) := by
    have hh := potential_bound hz ht bad (Y := A) (by intro C; simpa [rect] using ht.le)
    have e : value A F = 2 * total (had A F) := by simp [value,total,had,mul_sum,mul_assoc]
    rw [e] at hh
    have u : 0 ≤ U (weights z) F :=
      sum_nonneg fun p _ => mul_nonneg (mul_nonneg (weights_pos hz _).le
        (weights_pos hz _).le) (sq_nonneg _)
    have t : (0:ℝ) < r * τ^2/4 := by unfold r; positivity
    linarith only [u,t,hh]
  refine ⟨pos,fun C gap => ?_⟩
  obtain ⟨i,hi,he⟩ := lemma10 A hs h
  let X := approx (input A d) (atom d) i
  have near (D) : |rect (A - Oracle.raw d X) D| ≤ τ/2 := by
    rw [Oracle.restore h.1]
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt (s:ℝ) by positivity)
    exact ((he D).trans hb).trans_eq (by ring)
  have cap : 4*(l:ℝ)^2 * (mass d * ‖X‖)^2 ≤ r * τ^2 / 4 := by
    have u : mass d * ‖X‖ ≤ Real.sqrt s * τ / 2 := (pseudo_mono A h hi.le).2.trans hb
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (mass_nn h.1) (norm_nonneg X)) u 2) (by positivity))
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    unfold r
    push_cast
    exact le_of_eq (by ring)
  have side (t : ℝ) (eq : |t| = 2) : t*rect (had A F) C ≤ total (had A F) := by
    have low (p) (hin : inside C p) :
        normed d p.1 ≤ l * weights z p.1 ∧ normed d p.2 ≤ l * weights z p.2 := by
      simpa [rare] using gap p hin
    have cost := charge h.1 (weights_pos hz) (by positivity : (0:ℝ) < l) low X F eq
    have row := potential_bound hz ht bad (pert_near near C eq)
    rw [pert_value] at row
    linarith only [row,cost,cap]
  rcases le_total 0 (rect (had A F) C) with ha|ha
  · rw [abs_of_nonneg ha]; exact side 2 (by norm_num)
  · rw [abs_of_nonpos ha,mul_neg,← neg_mul]; exact side (-2) (by norm_num)

omit [Nonempty V] in
theorem vol_mono {w : V → ℝ} (hw : Prob w) {S T : V → Bool} (h : ∀ i, S i → T i) :
    vol w S ≤ vol w T := by
  apply sum_le_sum
  intro i _
  by_cases hi : S i
  · simp [hi,h i hi]
  · split <;> split <;> simp_all [hw.1 i]

omit [Nonempty V] in
theorem vol_one {w : V → ℝ} (hw : Prob w) (S : V → Bool) : vol w S ≤ 1 := by
  simpa [vol,show ∑ i, w i = 1 from hw.2] using vol_mono (S := S) (T := fun _ => true) hw
    (fun _ _ => rfl)

namespace Quad

def indicator (C : Cut V) (a b : ℝ) : X V := fun p =>
  if p.1 then if C.1 p.2 then a else 0 else if C.2 p.2 then b else 0

omit [Nonempty V] in
theorem cross_indicator (M : Mat V) (C : Cut V) (a b : ℝ) :
    cross M (indicator C a b) = a*b*rect M C := by
  rw [cross,rect,mul_sum]
  apply sum_congr rfl
  intro p _
  cases h : C.1 p.1 <;> cases g : C.2 p.2 <;> simp [indicator,inside,h,g]; ring

omit [Nonempty V] in
theorem sq_indicator (w : V → ℝ) (C : Cut V) (a b : ℝ) :
    (∑ i, w i * sq (indicator C a b) i) = a^2 * vol w C.1 + b^2 * vol w C.2 := by
  rw [vol,vol,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : C.1 i <;> cases g : C.2 i <;> simp [indicator,sq,h,g] <;> ring

theorem certificate_bound {M : Mat V} (vec : VectorEstimate M)
    {Q : Mat V → Cut V} {κ : ℕ} (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (hp : 0 < |rect M (Q M)|) {G : ℝ} (hg : ∀ C, |rect M C| ≤ G)
    (C : Cut V) {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    let w := certificate Q κ M
    2*a*b*|rect M C| ≤ (H κ:ℝ)*G*(a^2*vol w C.1 + b^2*vol w C.2) := by
  let w := certificate Q κ M
  have side (x : ℝ) (hx : x^2 = a^2) : 2*x*b*rect M C ≤
      (H κ:ℝ)*G*(a^2*vol w C.1 + b^2*vol w C.2) := by
    have hh := selected vec hk hq hp (indicator C x b)
    have v : 0 ≤ ∑ i, w i * sq (indicator C x b) i :=
      sum_nonneg fun i _ => mul_nonneg ((choose_prob M _ _).1 i) (by unfold sq; positivity)
    have g := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hg (Q M)) (by positivity : (0:ℝ) ≤ 8*κ+1)) v
    rw [cross_indicator,sq_indicator,hx] at hh
    rw [sq_indicator,hx] at g
    unfold H
    push_cast
    linarith only [hh,g]
  rcases le_total 0 (rect M C) with h|h
  · rw [abs_of_nonneg h]; exact side a rfl
  · rw [abs_of_nonpos h]
    linarith only [side (-a) (by ring)]

end Quad
end GraphRegularity.Algorithmic
