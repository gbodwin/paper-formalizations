import Spanning.InitialProgram

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def physicalCall (hn : 2 ≤ n) (R : ℕ) (a : Initial n L) (old : Banks n L)
    (x : Port.Tape n L R) (I : Input n) (u v : Vertex n) :=
  let t := Steps.run (allowance n L R) (physicalStart hn R a old x I)
  match t.1.join with
  | none => (false,4*t.2+3+1)
  | some y => (RAM.ordinaryAnswer y.code I u v,4*t.2+3+1+lookupCost n)

theorem physical_call (hn : 2 ≤ n) (h : Limits n L R) (a : Initial n L) (old : Banks n L)
    (x : Port.Tape n L R) (I : Input n) (u v : Vertex n) :
    physicalCall hn R a old x I u v = call hn L R x I u v := by
  rw [← banks_call hn h]
  simp only [physicalCall,physical_start hn h,banksCall]
  cases (Steps.run (allowance n L R) (banksStart hn L R x I)).1.join <;> rfl

open Classical in
theorem local_physical (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fintype.card (Port.Tape n L R) = 2^(Random.bits n L R) ∧
    (Random.bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    Fits L (allowance n L R) ∧
    (queryLimit n L R : K) ≤ 3081216000*n*(L:K)^6/ε + 10*L+15 ∧
    ∀ (I : Input n) (a : Initial n L) (old : Banks n L),
      (∀ x u v, (physicalCall hn R a old x I u v).2 ≤ queryLimit n L R) ∧
      (univ.filter fun t =>
        ¬∃ G, Spans I.graph G ∧ (G.card : K) ≤ (1+ε)*n ∧
          ∀ u v, ((physicalCall hn R a old t I u v).1 = true ↔ key u v ∈ G) ∧
            (physicalCall hn R a old t I u v).1 = ((Port.localTree hn L R t u v).run I).1).card *
              n^95 ≤ Fintype.card (Port.Tape n L R) := by
  intro L R
  obtain ⟨c,b,f,t,all⟩ := local_time hn ep es
  refine ⟨c,b,f,t,fun I a old => ?_⟩
  have h : Limits n L R := limits_for hn ep
  simp only [physical_call hn h]
  exact all I

end Spanning.Memory.Register
