import Spanning.OutOptional
import Spanning.OutTape

namespace Spanning.Out
open Finset Adjacency
variable {n c C : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

theorem total_time (I : Input n) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1)
    (c C : ℕ) (x : SeedFor I (request n c C ε)) :
    let q := obtainOracle I (request n c C ε) x
    (q.steps:K) ≤ (n:K)*rate n c C/ε ∧
      (∀ a, q.val = some a → RAM.Readable a) ∧
      Answers (optional n) q.val I (accepted I q.val) ∧ Spans I.graph (accepted I q.val) := by
  obtain ⟨t,r⟩ := every_oracle hn x
  exact ⟨(Nat.cast_le.mpr t).trans (rate_ok hn ep es c C),r⟩

open Classical in
theorem total_alternative (source : Holm c C) (cp : 0 < C)
    (I : Input n) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    let d := request n c C ε
    Polylog optional (fun _ _ => True) ∧
    (∀ x : SeedFor I d, let q := obtainOracle I d x
      (q.steps:K) ≤ (n:K)*rate n c C/ε ∧ (∀ a, q.val = some a → RAM.Readable a) ∧
        Answers (optional n) q.val I (accepted I q.val) ∧ Spans I.graph (accepted I q.val)) ∧
    ∃ b : ℕ, (b:K) ≤ (n:K)*rate n c C/ε ∧ Fintype.card (SeedFor I d) = 2^b ∧
      n^93*(univ.filter fun x : SeedFor I d =>
        (1+ε)*n < ((accepted I (obtainOracle I d x).val).card:K)).card ≤ 2^b := by
  intro d
  obtain ⟨_,b,cost,tape,bad⟩ := alternate_finite source cp I hn ep es
  refine ⟨reader_cost,total_time I hn ep es c C,b,cost,tape,le_trans ?_ bad⟩
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨m,large⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨m,?_⟩
  rintro ⟨_,a,H,e,_,ans,span,small⟩
  rw [e,accepted_eq span.1 ans] at large
  exact (not_lt_of_ge small) large

end Spanning.Out
