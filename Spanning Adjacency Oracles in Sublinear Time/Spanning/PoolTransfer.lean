import Spanning.CloudBridge

namespace Spanning.Lower.Exposure
open Finset
variable {X I : Type} {e : ℕ}

theorem transpose_yes (S : Finset X) (coins : Finset I) (f : I → X → Bool) :
    ∑ i ∈ coins, yes S (f i) = ∑ x ∈ S, yes coins (fun i => f i x) := by
  simp only [yes,Spanning.Lower.filter_sum]
  rw [sum_comm]

/-- A common set of at most e tapes can be lost in preprocessing.
The others are charged on both input laws without fixing a successful seed. -/
theorem transfer (S T : Finset X) (coins : Finset I) (f : I → X → Bool)
    (live : S.Nonempty)
    (gap : ∀ i ∈ coins, 12*yes S (f i)*T.card ≤ 12*yes T (f i)*S.card + S.card*T.card)
    (plant : ∀ x ∈ S, 2*coins.card ≤ 3*(yes coins (fun i => f i x)+e)) :
    7*coins.card*T.card ≤
      12*(∑ x ∈ T, yes coins (fun i => f i x))+12*e*T.card := by
  have g := sum_le_sum gap
  have j := sum_le_sum plant
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at g j
  rw [transpose_yes S coins f,transpose_yes T coins f] at g
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr live)
  linarith [Nat.mul_le_mul_right T.card j]

theorem trim (S : Finset X) (coins : Finset I) (R : X → Prop) [DecidablePred R] (score : X → ℕ)
    (enough : 7*S.card ≤ 8*(S.filter R).card)
    (mass : 7*coins.card*(S.filter R).card ≤
      12*(∑ x ∈ S.filter (R), score x) +
      12*e*(S.filter R).card) :
    coins.card*S.card ≤ 2*(∑ x ∈ S, score x) + 2*e*S.card := by
  have g := Nat.mul_le_mul_left coins.card enough
  have j := Nat.mul_le_mul_left e (card_filter_le S R)
  have k := sum_le_sum_of_subset (f := score) (filter_subset (R) S)
  linarith [Nat.zero_le (coins.card*S.card)]

end Spanning.Lower.Exposure
