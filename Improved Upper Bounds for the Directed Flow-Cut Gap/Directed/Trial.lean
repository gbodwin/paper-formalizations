import Directed.RoundLaw
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w d : Weights V} {B : ℝ}
  {G : V → V → Prop} [DecidableRel G]

abbrev Step (V : Type) := Pair V × ℝ
def loss (U : Finset V) (w d : Weights V) (x : Step V) :=
  hit U (w x.1) (d x.1) x.2
def gone (H : Finset (Pair V)) (d : Weights V) (x : Step V) :=
  covers H (d x.1) x.2

structure Trial (P : Finset (Pair V)) (w d : Weights V) where
  live : P.Nonempty
  cuts : ∀ j : ↥P, Levels (w j.val) (d j.val)

namespace Trial

def law (T : Trial P w d) : Law (Step V) where
  I := Σ j : ↥P, (T.cuts j).law.I
  wt i := (P.card:ℝ)⁻¹ * (T.cuts i.1).law.wt i.2
  out i := (i.1.val,(T.cuts i.1).law.out i.2)
  nn i := mul_nonneg (by positivity) ((T.cuts i.1).law.nn _)
  total := by
    have e : (P.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr T.live)).ne'
    simp [Fintype.sum_sigma,← mul_sum,Law.total,nsmul_eq_mul,e]

omit [LinearOrder V] in
theorem iter (T : Trial P w d) (f : Step V → ℝ) :
    (P.card:ℝ)*T.law.mean f =
    ∑ j : ↥P, (T.cuts j).law.mean (fun t => f (j.val,t)) := by
  have e : (P.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr T.live)).ne'
  change (P.card:ℝ)*(∑ i : Σ j : ↥P, (T.cuts j).law.I,
    ((P.card:ℝ)⁻¹ * (T.cuts i.1).law.wt i.2) * f (i.1.val,(T.cuts i.1).law.out i.2)) = _
  rw [Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,Law.mean]
  exact sum_congr rfl fun _ _ => by field_simp

omit [LinearOrder V] [DecidableRel G] in
theorem charge (T : Trial P w d) (h : OK G P U w B) :
    (P.card:ℝ)*T.law.mean (fun x => ((loss U w d x).card:ℝ)) ≤ W P U w := by
  rw [iter,W_eq]
  exact sum_le_sum fun j _ => price (T.cuts j) (h.nn j) _

omit [LinearOrder V] in
theorem cover (T : Trial P w d) (H : Finset (Pair V)) :
    (P.card:ℝ)*T.law.mean (fun x => ((gone H d x).card:ℝ)) = ∑ p ∈ H, Q P d p := by
  rw [iter]
  simp only [gone,crossed]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => (Q_eq P d p).symm

omit [LinearOrder V] in
theorem drawn (T : Trial P w d) (i : T.law.I) :
    (T.law.out i).1 ∈ P ∧ 0 ≤ (T.law.out i).2 ∧ (T.law.out i).2 < 1 :=
  ⟨i.1.property,(T.cuts i.1).range i.2⟩

theorem exists_trial (h : OK G P U w B) (hp : P.Nonempty) :
    Nonempty (Trial P w (dist G w)) := by
  exact ⟨hp,fun j => Classical.choice
    (levels_exist (h.nn j) (Program.metric_label (h.nn j) (h.far j)))⟩
end Trial

omit [DecidableRel G] [Fintype V] [LinearOrder V] in
theorem W_nn (h : OK G P U w B) : 0 ≤ W P U w :=
  sum_nonneg fun j hj => sum_nonneg fun x _ => h.nn ⟨j,hj⟩ x

omit [DecidableRel G] [Fintype V] [LinearOrder V] in
theorem W_mono (h : OK G P U w B) {P' : Finset (Pair V)} {U' : Finset V}
    (hp : P' ⊆ P) (hu : U' ⊆ U) : W P' U' w ≤ W P U w := by
  unfold W
  exact (sum_le_sum (fun j hj => sum_le_sum_of_subset_of_nonneg hu
    (fun x _ _ => h.nn ⟨j,hp hj⟩ x))).trans (sum_le_sum_of_subset_of_nonneg hp
      fun j hj _ => sum_nonneg fun x _ => h.nn ⟨j,hj⟩ x)

omit [DecidableRel G] [Fintype V] [LinearOrder V] in
theorem OK.shrink (h : OK G P U w B) {P' : Finset (Pair V)} {U' : Finset V}
    (hp : P' ⊆ P) (hu : U' ⊆ U) : OK G P' U' w B :=
  ⟨fun j => h.nn ⟨_,hp j.property⟩,fun j x hx => h.cap ⟨_,hp j.property⟩ x (hu hx),
    fun j => h.far ⟨_,hp j.property⟩⟩
end Directed.Adaptive
