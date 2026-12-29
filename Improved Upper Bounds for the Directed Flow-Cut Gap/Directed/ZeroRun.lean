import Directed.Process
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w z d : Weights V} {B b ρ : ℝ}
  {G : V → V → Prop} [DecidableRel G]

def bill (U : Finset V) : ℝ := Fintype.card V - (U.card:ℝ)
omit [LinearOrder V] in
theorem bill_nn (U : Finset V) : 0 ≤ bill U := sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ _))

theorem bill_next (t : Trial P z d) (U : Finset V) :
    t.law.mean (fun x => bill (rem U z d x)) =
    bill U + t.law.mean (fun x => ((loss U z d x).card:ℝ)) := by
  rw [← t.law.const (bill U),← t.law.add]
  apply congrArg t.law.mean
  funext x
  have hs : loss U z d x ⊆ U := filter_subset ..
  rw [bill,rem,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),bill]; ring

omit [LinearOrder V] in
theorem continuation (t : Trial P z d) (q : ∀ _ : t.law.I, Law (Finset V)) (f : Step V → ℝ)
    (h : ∀ i, (q i).mean bill ≤ f (t.law.out i)) : (t.law.bind q).mean bill ≤ t.law.mean f := by
  rw [Law.chain]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (t.law.nn i)

theorem zero_after (v : OK G P U z b) (hb : 0 ≤ b) (t : Trial P z (dist G z))
    (q : ∀ _ : t.law.I, Law (Finset V))
    (ih : ∀ i, OK G (tail P (t.law.out i)) (rem U z (dist G z) (t.law.out i)) z b →
      0 ≤ b → W (tail P (t.law.out i)) (rem U z (dist G z) (t.law.out i)) z = 0 →
      (q i).mean bill ≤ bill (rem U z (dist G z) (t.law.out i)))
    (hz : W P U z = 0) : (t.law.bind q).mean bill ≤ bill U := by
  apply (continuation t q (fun x => bill (rem U z (dist G z) x)) ?_).trans
  · rw [bill_next]
    have e := (t.charge v).trans_eq hz
    exact add_le_of_nonpos_right (nonpos_of_mul_nonpos_right e (Nat.cast_pos.mpr (card_pos.mpr t.live)))
  intro i
  have ve : OK G (tail P (t.law.out i)) (rem U z (dist G z) (t.law.out i)) z b :=
    v.shrink (erase_subset ..) sdiff_subset
  exact ih i ve hb (le_antisymm
    ((W_mono v (erase_subset ..) sdiff_subset).trans_eq hz) (W_nn ve))

theorem zero_run {p : Law (Finset V)} (h : Run G ρ P U w B p) (hr : 0 < ρ)
    (v : OK G P U w B) (hb : 0 ≤ B) (hz : W P U w = 0) : p.mean bill ≤ bill U := by
  induction h with
  | done => simp
  | @draw P U w B z b pick t q rest ih =>
    obtain ⟨vz,he⟩ := pick.valid v hb
    apply zero_after vz he t q ih
    cases pick with
    | stay => exact hz
    | adopt m e => exact ((mul_nonneg hr.le (W_nn m.valid)).not_gt (e.trans_eq hz)).elim

theorem charge_le (v : OK G P U z b) (hb : 0 ≤ b) (t : Trial P z (dist G z)) :
    t.law.mean (fun x => ((loss U z (dist G z) x).card:ℝ)) ≤ Fintype.card V*b :=
  le_of_mul_le_mul_left ((t.charge v).trans (W_bound v hb)) (Nat.cast_pos.mpr (card_pos.mpr t.live))
end Directed.Adaptive
