import Directed.TieEpoch
namespace Directed.Direct
open Finset Adaptive Maker Fair Ties
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P : Finset (Pair V)} {U : Finset V} {w d : Weights V} {B : ℝ}

theorem erased (t : Trial P w d) (U : Finset V) :
    P.card * t.law.mean (fun x => W (tail P x) U w) = (P.card - 1:ℝ)* W P U w := by
  rw [t.iter]
  have e (j : ↥P) : W (P.erase j.val) U w = W P U w - ∑ x ∈ U, w j.val x :=
    eq_sub_of_add_eq (sum_erase_add _ _ j.property)
  simp only [tail,Law.const,e,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [← show W P U w = ∑ j : ↥P, ∑ x ∈ U, w j.val x from W_eq ..]
  ring

omit [DecidableRel G] in
theorem stepCharge (v : OK G P U w B) (t : Trial P w d) (k : ℕ) (f : Step V → ℝ)
    (r : ∀ i, let x := t.law.out i
              f x ≤ Adaptive.bill (rem U w d x) +
                k * W (tail P x) (rem U w d x) w / (tail P x).card) :
    t.law.mean f ≤ Adaptive.bill U + (↑(k+1):ℝ)*W P U w / P.card := by
  have n : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr t.live)
  let scale : ℝ := k / (P.card-1:ℝ)
  have pos : 0 ≤ scale := div_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast card_pos.mpr t.live))
  have a : t.law.mean f ≤ t.law.mean (fun x => Adaptive.bill (rem U w d x)
      + scale * W (tail P x) U w) := by
    apply t.law.mono
    intro i
    apply (r i).trans
    apply add_le_add le_rfl
    have e : ((tail P (t.law.out i)).card:ℝ) = P.card-1 := by
      rw [tail,card_erase_of_mem (t.drawn i).1,Nat.cast_sub (card_pos.mpr t.live),Nat.cast_one]
    rw [e,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left
      (W_mono (v.shrink (erase_subset _ _) (Subset.refl U)) (Subset.refl _) sdiff_subset) pos
  rw [Law.add,Law.mul,bill_next] at a
  have z : scale*(P.card-1:ℝ) ≤ k := by
    unfold scale
    by_cases h : (P.card:ℝ)-1 = 0
    · rw [h,mul_zero]; positivity
    exact (div_mul_cancel₀ _ h).le
  apply a.trans
  apply le_of_mul_le_mul_left _ n
  rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ n.ne',Nat.cast_succ]
  have eq := congrArg (fun y => scale*y) (erased t U)
  linarith only [eq,mul_le_mul_of_nonneg_right z (W_nn v),t.charge v]

def prefixCost (G : V → V → Prop) [DecidableRel G] (w : Family V) (keep : Continue V) :
    ℕ → Log V → Finset (Pair V) → Finset V → Code (Finset V)
  | 0,_,_,U => .emit U
  | k+1,h,P,U =>
    if live : P.Nonempty then
      if keep h P U then
        Maker.draw G U w P live (fun j Y => prefixCost G w keep k ((j.val,Y)::h) (P.erase j.val) (U \ Y))
      else .emit U
    else .emit U

theorem lemma14 {u : Family V} {b : ℚ} (v : OK G P U (real u) b)
    (keep : Continue V) (log : Log V) (k : ℕ) :
    let c := prefixCost G u keep k log P U
    c.ok ∧ c.depth ≤ k*Fair.budget (Fintype.card V) ∧
      c.val Adaptive.bill ≤ Adaptive.bill U + k * W P U (real u) / P.card := by
  induction k generalizing P U log with
  | zero => simp [prefixCost,Code.val,Code.ok,Code.depth]
  | succ k ih =>
    have stop : Adaptive.bill U ≤ Adaptive.bill U + (↑(k+1):ℝ)*W P U (real u)/P.card :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (by positivity) (W_nn v)) (by positivity))
    rw [prefixCost]
    split
    · rename_i live
      split
      · let r := fun (j : ↥P) (Y : Finset V) =>
          prefixCost G u keep k ((j.val,Y)::log) (P.erase j.val) (U \ Y)
        have recs (j : ↥P) (Y : Finset V) :=
          ih (v.shrink (erase_subset j.val P) (sdiff_subset (t:=Y))) ((j.val,Y)::log)
        obtain ⟨ok,dep,t,_,law⟩ := faithful v live r (fun j y => (recs j y).1)
          (fun j y => (recs j y).2.1)
        rw [Nat.succ_mul,add_comm]
        refine ⟨ok,dep,?_⟩
        let f := fun x : Step V => if h : x.1 ∈ P then
          (r ⟨x.1,h⟩ (loss U (real u) (dist G (real u)) x)).val Adaptive.bill else 0
        have eq : (Maker.draw G U u P live r).val Adaptive.bill = t.law.mean f := by
          apply mul_left_cancel₀ (show (P.card:ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr live).ne')
          rw [law,t.iter]
          apply sum_congr rfl
          intro j _
          simp only [f,j.property,↓reduceDIte,Subtype.coe_eta]
          rfl
        apply eq.trans_le
        apply stepCharge v t k f
        intro i
        dsimp only
        rw [show f (t.law.out i) = _ from dite_eq_left (t.drawn i).1]
        exact (recs i.1 _).2.2
      exact ⟨trivial,Nat.zero_le _,stop⟩
    exact ⟨trivial,Nat.zero_le _,stop⟩
end Directed.Direct
