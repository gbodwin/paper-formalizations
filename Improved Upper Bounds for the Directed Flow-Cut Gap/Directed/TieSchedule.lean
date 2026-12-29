import Directed.TieStep
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

noncomputable section
open scoped Classical
variable {X : Type} (p : Law X) (q : p.I → Law (List X))
def consLaw : Law (List X) :=
  p.bind fun i => (q i).bind fun j => .pure (p.out i :: (q i).out j)

theorem cons_prob (A : X → Prop) :
    (consLaw p q).prob (fun xs => ∀ x ∈ xs, A x) =
    ∑ i, p.wt i * (if A (p.out i) then
      (q i).prob (fun xs => ∀ x ∈ xs, A x) else 0) := by
  rw [Law.prob,consLaw,Law.chain]
  apply sum_congr rfl
  intro i _
  by_cases h : A (p.out i)
  · simp [Law.chain,h,Law.prob]; left; simp [Law.mean]
  simp [Law.chain,h]

inductive Schedule (G : V → V → Prop) [DecidableRel G] (L ρ : ℝ) :
    ℕ → Law (List (Finset V)) → Prop where
  | done : Schedule G L ρ 0 (.pure [])
  | step {k : ℕ} {p : Law (Finset V)} {q : p.I → Law (List (Finset V))}
      (one : Original G L ρ p) (rest : ∀ i, Schedule G L ρ k (q i)) :
      Schedule G L ρ (k+1) (consLaw p q)

variable {G} {a : ℝ} {k : ℕ} {z : Law (List (Finset V))}
theorem Schedule.valid (h : Schedule G a ρ k z) (ha : 0 < a) :
    ∀ i, (z.out i).length = k ∧ ∀ u ∈ z.out i, Program.Transversal G a (univ \ u) := by
  induction h with
  | done => exact fun _ => ⟨rfl,fun _ hu => (List.not_mem_nil hu).elim⟩
  | @step k p q one _ ih =>
    intro i
    change (p.out i.1 :: (q i.1).out i.2.1).length = k+1 ∧
      ∀ u ∈ p.out i.1 :: (q i.1).out i.2.1, _
    simp only [List.length_cons,(ih i.1 i.2.1).1,List.forall_mem_cons]
    exact ⟨trivial,correct ha one i.1,(ih i.1 i.2.1).2⟩

theorem Schedule.product (h : Schedule G a ρ k z) (A : Finset V → Prop)
    (half : ∀ p, Original G a ρ p → p.prob A ≤ 1/2) :
    z.prob (fun us => ∀ u ∈ us, A u) ≤ (1/2:ℝ)^k := by
  induction h with
  | done => simp [Law.prob]
  | @step k p q one _ ih =>
    rw [cons_prob,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right (half p one) (by positivity : 0 ≤ (1/2:ℝ)^k))
    rw [Law.prob,Law.mean,sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (p.nn i)
    split
    · simpa using ih i
    simp
end
end Directed.Ties
