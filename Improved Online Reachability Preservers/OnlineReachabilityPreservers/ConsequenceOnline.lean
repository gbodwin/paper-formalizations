import OnlineReachabilityPreservers.ConsequenceRate
import OnlineReachabilityPreservers.ConsequenceFinite

/-! What would follow from the half benchmark printed in Lemma 39?
A quantitative dichotomy holds without a comparison hypothesis.
The final implication is conditional, independent of the paper's
unconditional Theorem 1. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset Separator
universe u
variable {V : Type u} [LinearOrder V] [Fintype V] {C B : ℕ}

theorem online_price_or_barrier (G : Arcs V) (D : List (V × V))
    (hn : 0 < Fintype.card V) (hp : 0 < D.length)
    (full : FullMaximum (Fintype.card V) D.length 4 B) (a : ℕ) :
    (sinkPreserver G D).card + D.length ≤ 10*(a+3)*B + 2*Fintype.card V ∨
      Barrier 4 a (Fintype.card V+D.length) := by
  obtain ⟨rows,ss,ok,total⟩ := online_account G D
  by_cases low : mass rows ≤ 10*(a+3)*B
  · exact Or.inl (total.trans (Nat.add_le_add_right low _))
  exact Or.inr (barrier_of_gap (by decide) hn hp full rows ss ok (lt_of_not_ge low))

/-- With a uniform constant K independent of the graph, requests and scale,
each prefix either meets the displayed offline rate with the indicated
factor or forces an obstruction at no larger combined budget. -/
theorem online_dichotomy :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (V : Type u) [LinearOrder V] [Fintype V] (G : Arcs V),
      (∀ D E : List (V × V), D <+: E → sinkPreserver G D ⊆ sinkPreserver G E) ∧
      ∀ (D : List (V × V)) (a : ℕ),
        let H := sinkPreserver G D
        H ⊆ G ∧ Preserves G H D ∧
        ((H.card : ℝ) ≤ (10*((a : ℝ)+3)*K+2)*sharp (Fintype.card V) D.length ∨
          Barrier 4 a (Fintype.card V+D.length)) := by
  obtain ⟨K,hK,prior⟩ := indexed_sharp
  refine ⟨K,hK,?_⟩
  intro V _ _ G
  refine ⟨fun D E h => sinkPreserver_prefix G h,?_⟩
  intro D a
  obtain ⟨sub,correct,_⟩ := sinkPreserver_spec G D
  refine ⟨sub,correct,?_⟩
  let H := sinkPreserver G D
  let n : ℝ := Fintype.card V
  let p : ℝ := D.length
  let L := 10*((a : ℝ)+3)*K+2
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have pos : 0 < K := zero_lt_one.trans_le hK
  have factor : 1 ≤ L := by unfold L; nlinarith
  have rate := sharp_lower hn hp
  have weak : sharp n p ≤ L*sharp n p := le_mul_of_one_le_left (hn.trans rate) factor
  have cap : (H.card : ℝ) ≤ n^2 := by
    have le := card_le_univ H
    rw [Fintype.card_prod,← pow_two] at le
    unfold n
    exact_mod_cast le
  by_cases empty : Fintype.card V = 0
  · have hz : n = 0 := by simp [n,empty]
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at cap
    exact Or.inl (cap.trans ((hn.trans rate).trans weak))
  by_cases none : D = []
  · have z : H = ∅ := by simp [H,sinkPreserver,liftedRun,none]
    have zero : (H.card : ℝ) = 0 := by simp [z]
    exact Or.inl (zero.le.trans ((hn.trans rate).trans weak))
  have nv := Nat.pos_of_ne_zero empty
  have qp := List.length_pos_iff.mpr none
  by_cases middle : p ≤ n^2
  · obtain ⟨B,full,_,_⟩ := full_exists nv qp 4
    rcases online_price_or_barrier G D nv qp full a with bound|bad
    · left
      have total : (H.card : ℝ) + p ≤ 10*((a : ℝ)+3)*B+2*n := by
        unfold H n p
        exact_mod_cast bound
      have byRate : (B : ℝ) ≤ sharp n p*K := prior full qp middle
      have cost := mul_le_mul_of_nonneg_left byRate (by positivity : 0 ≤ 10*((a : ℝ)+3))
      change (H.card : ℝ) ≤ (10*((a : ℝ)+3)*K+2)*sharp n p
      linarith only [hp,total,cost,rate]
    exact Or.inr bad
  exact Or.inl (cap.trans ((sharp_large (Nat.cast_pos.mpr nv) (le_of_not_ge middle)).trans weak))

/-- Conditional diagnostic for the printed half benchmark at cutoff four.
No form of this hypothesis is used by the proof of Theorem 1. -/
theorem printed_four_implies_online_offline_rate (claim : Printed 4 C) :
    ∃ L : ℝ, 0 < L ∧ ∀ (V : Type u) [LinearOrder V] [Fintype V] (G : Arcs V),
      (∀ D E : List (V × V), D <+: E → sinkPreserver G D ⊆ sinkPreserver G E) ∧
      ∀ D : List (V × V),
        let H := sinkPreserver G D
        let n : ℝ := Fintype.card V
        let p : ℝ := D.length
        H ⊆ G ∧ Preserves G H D ∧
          (H.card : ℝ) ≤ L*(n+n^(3/4:ℝ)*p^(1/2:ℝ)+n^(2-Real.sqrt 2)*p^(1/Real.sqrt 2)) := by
  obtain ⟨K,hK,all⟩ := online_dichotomy.{u}
  have pos := zero_lt_one.trans_le hK
  refine ⟨10*((C : ℝ)+3)*K+2,by positivity,?_⟩
  intro V _ _ G
  obtain ⟨grow,run⟩ := all V G
  refine ⟨grow,fun D => ?_⟩
  obtain ⟨sub,ok,cases⟩ := run D C
  exact ⟨sub,ok,cases.resolve_right (fun h => h.excludes (short_of_printed claim))⟩

end OnlineReachabilityPreservers.Comparison
