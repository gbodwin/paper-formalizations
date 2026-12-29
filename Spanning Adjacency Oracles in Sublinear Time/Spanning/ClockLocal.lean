import Spanning.ClockQuery
import Spanning.ClockLimit

namespace Spanning.Memory.CPU
open Sampling Sampling.Machine Random Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

theorem query_time (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    (queryLimit n L R : K) ≤ 3081216000*n*(L:K)^6/ε + 10*L+15 := by
  intro L R
  have p := price_bound hn ep es
  change (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε at p
  rw [queryLimit,show height n = L+L from rfl]
  push_cast
  have e : 3081216000*(n:K)*(L:K)^6/ε = 4*(770304000*n*(L:K)^6/ε) := by ring
  rw [e]
  linarith

open Classical in
theorem clocked_local (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fintype.card (Port.Tape n L R) = 2^(Random.bits n L R) ∧
    (Random.bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    Bounds.Fits L (allowance n L R) ∧
    (queryLimit n L R : K) ≤ 3081216000*n*(L:K)^6/ε + 10*L+15 ∧
    ∀ I : Input n,
      (∀ a u v, (invoke hn L R a I u v).2 ≤ queryLimit n L R) ∧
      (univ.filter fun t => ¬Consistent hn ε L R t I).card * n^95 ≤
        Fintype.card (Port.Tape n L R) := by
  intro L R
  obtain ⟨card,b,_,all⟩ := scalar_oracle hn ep es
  have h := Bounds.limits_for hn ep
  refine ⟨card,b,Bounds.allowance_fits h,query_time hn ep es,?_⟩
  intro I
  refine ⟨fun a u v => always_fast hn a I u v,?_⟩
  apply le_trans _ ((all I).2)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro a ha
  obtain ⟨leg,no⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨leg,fun g => no (consistent_of_success hn h.basic.1 h.basic.2.2.1 a I ε g)⟩

end Spanning.Memory.CPU
