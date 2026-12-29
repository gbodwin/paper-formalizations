import Separator18
import InnerSuccess
import GraphRegularity.Gate
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Algorithmic
open Learn Oracle
variable {V : Type} [Fintype V]

def U (e : V → ℝ) (F : Mat V) := ∑ p, e p.1 * e p.2 * F p ^ 2

theorem potential_bound [Nonempty V] {z : V → ℝ} (hz : Prob z) {A : Mat V} {τ : ℝ}
    {Q : Mat V → Cut V} {r : ℕ} (ht : 0 < τ) (bad : ¬passed A τ Q r z) {Y : Mat V}
    (near : ∀ C, |rect (A-Y) C| ≤ τ) :
    U (weights z) (trial A τ Q z r).F + r*τ^2/4 ≤ value Y (trial A τ Q z r).F := by
  let e := weights z
  let w := walk A e τ Q r
  have he := weights_pos hz
  have hm := weights_mass hz
  have hh : raw e (input Y e) = Y := by
    funext p
    exact div_mul_cancel₀ _ (root_pos he p).ne'
  have bn : 2*τ < |reading A e Q w| := by
    unfold passed at bad
    rw [trial_R _ _ _ hz] at bad
    exact lt_of_not_ge bad
  have h := potential A e τ Q he (hm.symm ▸ (by norm_num : (0:ℝ) < 2)) ht
    (Y := input Y e) (by rw [hh]; exact near) r bn
  have eq : U e (decode e w) = ‖w‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_congr rfl
    intro p _
    rw [decode,div_pow,← root_sq he p,mul_div_cancel₀ _ (pow_pos (root_pos he p) 2).ne']
  rw [trial_F _ _ _ hz,← inner_formula he Y w,eq]
  rw [hm,norm_sub_sq_real] at h
  linarith only [h]

def pert (A X : Mat V) (C : Cut V) (t : ℝ) : Mat V :=
  fun p => A p - if inside C p then t*(A p-X p) else 0

theorem pert_near {A X : Mat V} {τ : ℝ} (near : ∀ C, |rect (A-X) C| ≤ τ/2)
    (C : Cut V) {t : ℝ} (ht : |t| = 2) (B : Cut V) : |rect (A - pert A X C t) B| ≤ τ := by
  have eq : rect (A - pert A X C t) B = t * rect (A-X) (Positive.meet C B) := by
    rw [rect,rect,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [Positive.meet_in]
    cases h : inside C p <;> cases g : inside B p <;> simp [pert,h]
  rw [eq,abs_mul,ht]
  linarith only [near (Positive.meet C B)]

theorem pert_value (A X F : Mat V) (C : Cut V) (t : ℝ) :
    value (pert A X C t) F =
    2 * total (had A F) - 2*t*rect (had A F) C + 2*t*rect (had X F) C := by
  unfold value rect total
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  cases h : inside C p <;> simp [pert,had,h] <;> ring

theorem charge [Nonempty V] {d e : V → ℝ} (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    {L : ℝ} (hl : 0 < L) {C : Cut V}
    (low : ∀ p, inside C p → normed d p.1 ≤ L * e p.1 ∧ normed d p.2 ≤ L * e p.2)
    (X : Vec (V × V)) (F : Mat V) {t : ℝ} (ht : |t| = 2) :
    2*t*rect (had (raw d X) F) C ≤ 4*L^2*(mass d * ‖X‖)^2 + U e F := by
  have hm := positive_mass hd
  rw [mul_pow (mass d),EuclideanSpace.real_norm_sq_eq,U,rect,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  split
  · rename_i h
    have hp := (div_le_iff₀ hm).mp (low p h).1
    have hq := (div_le_iff₀ hm).mp (low p h).2
    have b : (t*root d p)^2 ≤ (4*L^2) * mass d ^ 2 * e p.1 * e p.2 := by
      rw [mul_pow,← sq_abs t,ht,root_sq hd]
      have j := mul_le_mul hp hq (hd _).le ((hd _).le.trans hp)
      linarith only [j]
    have a := Learn.single (y := X p) (f := F p) hm (by positivity) b
    unfold had raw
    linarith only [a]
  · rw [mul_zero]
    have := he p.1
    have := he p.2
    positivity

end GraphRegularity.Algorithmic
