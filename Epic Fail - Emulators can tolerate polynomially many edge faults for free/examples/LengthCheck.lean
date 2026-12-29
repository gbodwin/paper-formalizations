import EpicFail.NoUniform
open EpicFail.Pack EpicFail.LongLegs
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
-- One exact prime from the companion's selector, tested as a separate client.
theorem prime37 : ∃ S : Finset (ZMod 37), S.card = 4 ∧ Family (graph S) 37 ∧
    ∃ s t : V S, ∃ P : Finset (List (V S) × List (V S)),
      (∀ p ∈ P, Pair (graph S) s t 18 p) ∧
      23 * mean (graph S)^17 < (P.card : ℝ) := by
  obtain ⟨S,hs,T⟩ := prime_family 37 (by decide)
  obtain ⟨s,t,P,h,_,r⟩ := T.pairs
  have lb : (23:ℝ) < (2:ℝ)^18 / (8*(37:ℝ)^2) := by norm_num
  have dp : 0 < mean (graph S) := lt_of_lt_of_le (by norm_num) T.avg.1
  refine ⟨S,hs,T,s,t,P,h,?_⟩
  apply (lt_div_iff₀ (by positivity : 0 < mean (graph S)^17)).mp
  exact lb.trans_le r
#print axioms prime37
