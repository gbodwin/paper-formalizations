import Repair.Alarm
noncomputable section
namespace Directed.Pace
open Finset Adaptive Fair Ties Maker Witness
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P R : Finset (Pair V)} {U Z : Finset V} {w y : Weights V}
  {B ε T ρ F : ℝ} {k t h r D : ℕ}

theorem current (cfg : Settings (Fintype.card V) h r D ε T ρ F)
    (v : OK G P U w B) (hb : 0 ≤ B) (ht : B ≤ T)
    (sub : R ⊆ P) (left : Z ⊆ U) (m : Adaptive.Min G R Z B y)
    (stay : W R Z w ≤ ρ * W R Z y)
    (safe : alarm G P (dist G w) k t Z ≠ 1) :
    k * W R Z w ≤ 4*F*t*P.card := by
  have f := cfg.fee
  by_cases pos : 0 < W R Z w
  · obtain ⟨j,_,size,p,hp⟩ := witness cfg (v.shrink sub left) hb ht m stay pos
    obtain ⟨_,live,high⟩ := mem_filter.mp hp
    have e : (k:ℝ)*Q P (dist G w) p ≤ 2*(t:ℝ)*P.card := by
      by_contra! big
      exact safe (ite_eq_left ⟨p,mem_filter.mpr ⟨mem_univ _,big⟩,live.1,live.2.2⟩)
    have top := high.trans (mul_le_mul_of_nonneg_left (Q_shrink _ _ sub _) f.le)
    have bound : W R Z w ≤ 2*F*Q P (dist G w) p := by linarith
    linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left e f.le]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt pos)).trans (by positivity)

theorem half_phase (cfg : Settings (Fintype.card V) h r D ε T ρ F)
    (v : OK G P U w B) (hb : 0 ≤ B) (ht : B ≤ T)
    (sub : R ⊆ P) (left : Z ⊆ U) (m : Adaptive.Min G R Z B y)
    (stay : W R Z w ≤ ρ * W R Z y)
    (safe : alarm G P (dist G w) k t Z ≠ 1) :
    2 * W R Z w < W P U w ∨ k * W P U w ≤ 8*F*t*P.card := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  linarith only [current cfg v hb ht sub left m stay safe,
    mul_le_mul_of_nonneg_left (le_of_not_gt no) (Nat.cast_nonneg (α:=ℝ) k)]

theorem active_policy (cfg : Settings (Fintype.card V) h r D ε T ρ F)
    {u : Family V} {b : ℚ} {s : Policy V} {past : List (Finset V)} {log : Log V}
    {cmp : ℚ → ℚ → Bool} (test : Test cmp ρ) (legal : Legal G s)
    (v : OK G P U (real u) b) (hb : (0:ℝ) ≤ b) (ht : (b:ℝ) ≤ T)
    (sub : R ⊆ P) (left : Z ⊆ U)
    (go : continuing s past u b cmp log R Z = true)
    (safe : alarm G P (dist G (real u)) k t Z ≠ 1) :
    k*W R Z (real u) ≤ 4*F*t*P.card ∧
    (2*W R Z (real u) < W P U (real u) ∨ k*W P U (real u) ≤ 8*F*t*P.card) := by
  have e := v.shrink sub left
  have m := minimal G s past log legal e hb
  have a : 0 ≤ weight R Z u := (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn e)
  have c : 0 ≤ weight R Z (propose s past log R Z u b) :=
    (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn m.valid)
  have spec := test _ _ a c
  rw [weight_cast,weight_cast] at spec
  have use := le_of_not_gt fun q => by
    have h := spec.mpr q
    simp [continuing,h] at go
  exact ⟨current cfg v hb ht sub left m use safe,half_phase cfg v hb ht sub left m use safe⟩
end Directed.Pace
