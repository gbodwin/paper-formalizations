import Directed.Average
import Directed.Process
noncomputable section
namespace Directed.Adaptive
open Finset Witness
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P : Finset (Pair V)} {U : Finset V} {w : Weights V} {B s : ℝ} {i : ℕ} {a b : V}

def Live (G : V → V → Prop) (U : Finset V) (a b : V) := a ∈ U ∧ Can G U a b

/-- Joint probability of drawing i more times with these weights AND still
having a path. Any prefix may terminate the epoch before the next draw. -/
inductive Prefix (G : V → V → Prop) [DecidableRel G] (w : Weights V) (a b : V) :
    Finset (Pair V) → Finset V → ℕ → ℝ → Prop where
  | last {P U : _} : Prefix G w a b P U 0 (if Live G U a b then 1 else 0)
  | halt {P U k : _} : Prefix G w a b P U (k+1) 0
  | next {P U k : _} (t : Trial P w (dist G w)) (f : t.law.I → ℝ)
      (rest : ∀ j, Prefix G w a b (tail P (t.law.out j))
        (rem U w (dist G w) (t.law.out j)) k (f j)) :
      Prefix G w a b P U (k+1) (∑ j, t.law.wt j * f j)

theorem dead (run : Prefix G w a b P U i s) (no : ¬Live G U a b) : s = 0 := by
  induction run with
  | last => simp [no]
  | halt => rfl
  | next t f _ ih =>
    exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (ih j (fun e =>
      no ⟨(mem_sdiff.mp e.1).1,e.2.mono sdiff_subset⟩))

def miss (d : Weights V) (a b : V) (j : Pair V) := 1 - gain (d j) a b

theorem miss_nn (v : OK G P U w B) : ∀ j ∈ P, 0 ≤ miss (dist G w) a b j := by
  intro j hj
  have hd := Program.metric_label (v.nn ⟨j,hj⟩) (v.far ⟨j,hj⟩)
  exact sub_nonneg.mpr (max_le zero_le_one (sub_le_iff_le_add.mpr
    ((hd.hi b).trans (le_add_of_nonneg_right (hd.lo a)))))

theorem stopped (run : Prefix G w a b P U i s) (v : OK G P U w B) (hi : i ≤ P.card) :
    s ≤ (avg P (miss (dist G w) a b))^i := by
  induction run with
  | last => rw [pow_zero]; split <;> simp
  | halt => exact pow_nonneg (avg_nn (miss_nn v)) _
  | @next P U k t f rest ih =>
    let d := dist G w
    let g := miss d a b
    have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr t.live)
    apply le_of_mul_le_mul_left _ hn
    apply le_trans _ (maclaurin_step (miss_nn v) hi)
    rw [← sum_attach P (fun j => g j*(avg (P.erase j) g)^k),← univ_eq_attach]
    change (P.card:ℝ)*(∑ j : Σ z : ↥P, (t.cuts z).law.I,
      ((P.card:ℝ)⁻¹*(t.cuts j.1).law.wt j.2)*f j) ≤ _
    rw [Fintype.sum_sigma,mul_sum]
    apply sum_le_sum
    intro j _
    let r := (avg (P.erase j.val) g)^k
    let q := (t.cuts j).law
    let hit := fun z : ℝ => if d j.val a ≤ z ∧ z < d j.val b then (1:ℝ) else 0
    have e : q.mean hit = gain (d j.val) a b := (t.cuts j).exactLaw _ _
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
    have eq : g j.val*r = q.mean (fun z => r-r*hit z) := by
      rw [Law.sub,Law.const,Law.mul,e]; unfold g miss; ring
    rw [eq,mul_sum]
    apply sum_le_sum
    intro l _
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
    apply mul_le_mul_of_nonneg_left _ (q.nn l)
    dsimp only [hit]
    split
    · rename_i h
      rw [mul_one,sub_self]
      apply le_of_eq
      apply dead (rest ⟨j,l⟩)
      intro path
      let x := t.law.out ⟨j,l⟩
      have bad : ∀ y ∈ rem U w d x, ¬ Slice (w j.val) (d j.val) (q.out l) y := by
        intro y hy sl
        exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,sl⟩)
      rcases separate (Program.metric_label (v.nn j) (v.far j)).edge path.2 h.1 h.2 with sl|⟨y,hy,sl⟩
      · exact bad _ path.1 sl
      · exact bad y hy sl
    · rw [mul_zero,sub_zero]
      refine ih ⟨j,l⟩ (v.shrink (erase_subset ..) sdiff_subset) ?_
      change k ≤ (P.erase j.val).card
      rw [card_erase_of_mem j.property]
      omega

theorem lemma16 (run : Prefix G w a b P U i s) (v : OK G P U w B) (hi : i ≤ P.card) :
    s ≤ (1-Q P (dist G w) (a,b)/P.card)^i := by
  by_cases h : P = ∅
  · subst P; simp at hi; subst i; simpa using stopped run v (by simp)
  have hn := (Nat.cast_pos (α:=ℝ)).mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
  apply (stopped run v hi).trans_eq
  simp only [avg,miss,Q,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,div_self hn.ne']
end Directed.Adaptive
