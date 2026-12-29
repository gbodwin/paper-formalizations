import Spanning.FiniteDirect

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def draws (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  let p := CPU.execute I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  Register.direct L I p (15*n+12+first.steps) a

theorem draws_eq (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n) :
    draws hn L R a I = preprocess hn L R a I := direct_eq (space h) _ _ _ _ le_rfl (legal_program I hn h)

open Classical in
theorem direct_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fits L (bits n L R) ∧ (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ I : Input n, Legal I L (program hn L R I) ∧
      (∀ t, draws hn L R t I = preprocess hn L R t I) ∧
      (univ.filter fun t => ¬Meter.success I ε (allowance n L R)
        (draws hn L R t I)).card * n^95 ≤ Fintype.card (Port.Tape n L R) := by
  intro L R
  have h : Limits n L R := limits_for hn ep
  obtain ⟨_,_,price,all⟩ := scalar_oracle hn ep es
  refine ⟨(tape_cap h).2.2,price,fun I => ⟨legal_program I hn h,fun t => draws_eq hn h t I,?_⟩⟩
  simp only [draws_eq hn h]
  exact (all I).2

end Spanning.Memory.Register
