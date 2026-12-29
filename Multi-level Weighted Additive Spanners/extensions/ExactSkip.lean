import Contrast

namespace MLWAS.Amended
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {A : Family V} {S : Finset V} {J D K : Edges V}

/-- The approved algorithm. A covered demand must be dropped. The
    original cost/value comparison is invoked only for an uncovered one. -/
inductive Scan (G : Graph V) (A : Family V) : Edges V → Edges V → Edges V → Prop
  | stop (H : Edges V) : Scan G A H ∅ H
  | drop {x y : V} {D H K : Edges V} :
      s(x,y) ∉ D → Covers G H (2*G.W) x y → Scan G A H D K →
      Scan G A H (insert s(x,y) D) K
  | consider {x y : V} {D H F K : Edges V} {d : ℕ} :
      s(x,y) ∉ D → ¬ Covers G H (2*G.W) x y →
      F ⊆ G.E → Trace G x y d F → Short G x y d →
      Scan G A (buy G A H F x y d) D K →
      Scan G A H (insert s(x,y) D) K

theorem scan_exists (G : Graph V) (A : Family V) (H D : Edges V) :
    ∃ K, Scan G A H D K := by
  induction D using Finset.induction_on generalizing H with
  | empty => exact ⟨_,.stop _⟩
  | @insert e D n ih =>
    induction e using Sym2.ind with
    | _ x y =>
      by_cases c : Covers G H (2*G.W) x y
      · obtain ⟨_,p⟩ := ih H
        exact ⟨_,.drop n c p⟩
      have reach : ∃ d, Walk G G.E x y d := by
        by_contra h
        exact c (fun k w => (h ⟨k,w⟩).elim)
      obtain ⟨d,F,s,t,u⟩ := shortest reach
      obtain ⟨K,p⟩ := ih (buy G A H F x y d)
      exact ⟨K,.consider n c s t u p⟩

theorem zero_fee (tr : Scan G A J D K) : Spending.Pass G A J D K 0 := by
  induction tr with
  | stop => exact .stop _
  | drop n c _ ih => exact .drop n c ih
  | consider n c s t u _ ih =>
    simpa only [Spending.fee,ite_eq_right c,Nat.zero_add] using Spending.Pass.step n s t u ih

variable [Fintype V]

def Output (G : Graph V) (S : Finset V) (K : Edges V) :=
  if 0 < printed G S then
    ∃ A J, Phase G (printed G S) univ A J ∧ Scan G A J (Layer.requests S) K
  else K = ∅

theorem output_exists (G : Graph V) (S : Finset V) : ∃ K, Output G S K := by
  unfold Output
  by_cases h : 0 < printed G S
  · obtain ⟨A,J,p⟩ := cluster G univ h
    obtain ⟨K,t⟩ := scan_exists G A J (Layer.requests S)
    exact ⟨K,by rw [ite_eq_left h]; exact ⟨A,J,p,t⟩⟩
  exact ⟨∅,by rw [ite_eq_right h]⟩

theorem all_runs (tr : Output G S K) :
    Spans G K (2*G.W) S ∧
    (K.card:ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W) ∧
    (K.card:ℝ) ≤ 12*Fintype.card V*G.W*Real.sqrt S.card := by
  unfold Output at tr
  split at tr
  next h =>
    obtain ⟨A,J,p,t⟩ := tr
    obtain ⟨sp,_,b⟩ := Spending.bound h p (zero_fee t)
    simp only [Nat.cast_zero,add_zero] at b
    refine ⟨sp,b,b.trans ?_⟩
    have w : (1:ℝ) ≤ G.W := by
      have q : 0 < G.W := by
        by_contra! e
        simp [printed,Nat.eq_zero_of_le_zero e] at h
      exact_mod_cast q
    have z : Real.sqrt G.W ≤ G.W := by
      nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ G.W),Real.sqrt_nonneg (G.W:ℝ)]
    rw [Real.sqrt_mul (by positivity),mul_comm (Real.sqrt (S.card:ℝ)),← mul_assoc]
    gcongr
  next h =>
    subst K
    have q := Guarded.uniform G S
    rw [Guarded.solve,dite_eq_right h] at q
    exact ⟨q.1,q.2,by simp only [card_empty,Nat.cast_zero]; positivity⟩

theorem section_two (G : Graph V) (S : Finset V) :
    (∃ K, Output G S K) ∧ ∀ K, Output G S K →
      Spans G K (2*G.W) S ∧
      (K.card:ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W) ∧
      (K.card:ℝ) ≤ 12*Fintype.card V*G.W*Real.sqrt S.card :=
  ⟨output_exists G S,fun _ => all_runs⟩
end
end MLWAS.Amended
