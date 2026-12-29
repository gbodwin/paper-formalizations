import EpicFail.Boundary
open EpicFail
#print axioms EpicFail.Wenger.baseline
#print axioms EpicFail.Pairs.failure
#print axioms EpicFail.Review.one_four_poly
#print axioms EpicFail.Search.build_with_cost
#print axioms EpicFail.Odd.no_one_meet
#print axioms EpicFail.Review.oversized
#print axioms EpicFail.Search.adjacent
#check EpicFail.Wenger.baseline
#check EpicFail.Search.build_with_cost
theorem oversized_simple {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}
    (sz : Fintype.card V = n) (hn : 0 < n) (E : Edges V) (hs : ∀ x, s(x,x) ∉ E)
    (w : Weight V) (f k C : ℕ) (hk : 0 < k) (large : C*n < f) :
    ∃ H ⊆ E, ∃ ht : ∀ x, s(x,x) ∉ H,
      Review.WalkEFT E H hs ht w f (2*k-1) ∧ C*H.card < n*f ∧ C*H.card^2 < n^3*f := by
  obtain ⟨H,sub,eft,_⟩ := greedy_certificate E w f k hk
  have le := Two.simple_size H
  rw [sz] at le
  refine ⟨H,sub,fun x hx => hs x (sub hx),(Review.walk_iff _ _).mpr eft,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ le).trans_lt (lt_of_eq_of_lt
      (by ring : C*n^2 = n*(C*n)) (Nat.mul_lt_mul_of_pos_left large hn))
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans_lt (lt_of_eq_of_lt
      (by ring : C*(n^2)^2 = n^3*(C*n)) (Nat.mul_lt_mul_of_pos_left large (by positivity)))
#print axioms oversized_simple
