import Spanning.FiniteClock

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def call (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) (u v : Vertex n) :=
  let t := Steps.run (allowance n L R) (start hn L R a I)
  match t.1.join with
  | none => (false,4*t.2+3+1)
  | some x => (RAM.ordinaryAnswer x.code I u v,4*t.2+3+1+lookupCost n)

theorem call_eq (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n)
    (u v : Vertex n) : call hn L R a I u v = invoke hn L R a I u v := by
  simp only [call,start_same hn h,invoke,limited]
  cases (Steps.run (allowance n L R) (boot hn L R a I)).1.join <;> rfl

open Classical in
theorem local_time (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fintype.card (Port.Tape n L R) = 2^(Random.bits n L R) ∧
    (Random.bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    Fits L (allowance n L R) ∧
    (queryLimit n L R : K) ≤ 3081216000*n*(L:K)^6/ε + 10*L+15 ∧
    ∀ I : Input n,
      (∀ a u v, (call hn L R a I u v).2 ≤ queryLimit n L R) ∧
      (univ.filter fun t =>
        ¬∃ G, Spans I.graph G ∧ (G.card : K) ≤ (1+ε)*n ∧
          ∀ u v, ((call hn L R t I u v).1 = true ↔ key u v ∈ G) ∧
            (call hn L R t I u v).1 = ((Port.localTree hn L R t u v).run I).1).card * n^95 ≤
        Fintype.card (Port.Tape n L R) := by
  intro L R
  obtain ⟨c,b,f,t,all⟩ := clocked_local hn ep es
  refine ⟨c,b,f,t,fun I => ?_⟩
  have h : Limits n L R := limits_for hn ep
  refine ⟨fun t u v => ?_,?_⟩
  · rw [call_eq hn h]
    exact (all I).1 t u v
  · apply le_trans _ (all I).2
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    obtain ⟨mem,bad⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨mem,?_⟩
    rintro ⟨G,s,c,g⟩
    apply bad
    refine ⟨G,s,c,fun u v => ?_⟩
    rw [call_eq hn h]
    exact g u v

end Spanning.Memory.Register
