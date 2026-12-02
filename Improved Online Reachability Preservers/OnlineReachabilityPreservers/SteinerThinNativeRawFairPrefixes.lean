import OnlineReachabilityPreservers.SteinerThinNativeRawFairSimple

/-! The cumulative native clock when the fixed fair array is reused after each arrival. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators

private theorem thinSimpleSourceLength_prefix_le {n : ℕ} (graph : List (Fin n × Fin n)) (cutoff : List Bool)
    {D E : List (Fin n × Fin n)} (part : D<+:E) :
    steinerUnaryThinServiceSimpleSourceLength graph D cutoff≤
      steinerUnaryThinServiceSimpleSourceLength graph E cutoff := by
  obtain ⟨tail,rfl⟩ := part
  simp only [steinerUnaryThinServiceSimpleSourceLength,steinerUnaryThinChronologicalQueue,List.flatMap_append,
    List.length_map,List.length_append]
  omega

/-- The complete runs on all revealed prefixes have a polynomial total transition allowance.
The input graph, cutoff and one fair array are shared across all invocations. -/
theorem steinerUnaryThinFairSimpleSelectionPrefixClock_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoff : List Bool) :
    let clock D := steinerUnaryThinFairSimpleSelectionClock.eval (steinerUnaryThinServiceSimpleSourceLength graph D cutoff)
    (∑ i ∈ range (requests.length+1), clock (requests.take i))≤(requests.length+1)*clock requests := by
  intro clock
  have increasing : Monotone steinerUnaryThinFairSimpleSelectionClock.eval := by
    intro a b order
    change steinerUnaryThinFairSimpleSelectionClock.eval a≤steinerUnaryThinFairSimpleSelectionClock.eval b
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))
  have below (i : ℕ) : clock (requests.take i)≤clock requests :=
    increasing (thinSimpleSourceLength_prefix_le graph cutoff (List.take_prefix i requests))
  calc
    _ ≤ ∑ _ ∈ range (requests.length+1), clock requests := sum_le_sum (fun i _ => below i)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]

/-- The number of prefix invocations is also bounded by the original serialized input size. -/
noncomputable def steinerUnaryThinFairSimpleSelectionPrefixClock : Polynomial ℕ :=
  (Polynomial.X+1)*steinerUnaryThinFairSimpleSelectionClock

theorem steinerUnaryThinFairSimpleSelectionPrefixClock_polytime {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoff : List Bool) :
    let X := steinerUnaryThinServiceSimpleSourceLength graph requests cutoff
    (∑ i ∈ range (requests.length+1), steinerUnaryThinFairSimpleSelectionClock.eval
      (steinerUnaryThinServiceSimpleSourceLength graph (requests.take i) cutoff))≤
      steinerUnaryThinFairSimpleSelectionPrefixClock.eval X := by
  intro X
  have queueSize (D : List (Fin n × Fin n)) : D.length≤(steinerUnaryThinChronologicalQueue D).length := by
    induction D with
    | nil => exact Nat.zero_le _
    | cons demand rest ih =>
      simp only [steinerUnaryThinChronologicalQueue,List.length_map,List.length_cons,List.flatMap_cons,List.length_append] at ih ⊢
      rw [steinerForestOriginalRoundArrivalWord_length]
      omega
  have count : requests.length≤X := by
    have bound := queueSize requests
    dsimp only [X,steinerUnaryThinServiceSimpleSourceLength]
    omega
  apply (steinerUnaryThinFairSimpleSelectionPrefixClock_le graph requests cutoff).trans
  simp only [steinerUnaryThinFairSimpleSelectionPrefixClock,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right count 1)

end OnlineReachabilityPreservers
