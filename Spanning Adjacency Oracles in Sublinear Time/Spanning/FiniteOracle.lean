import Spanning.FiniteTimed

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def process (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  let p := CPU.execute I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  Register.timed L I p (15*n+12+first.steps) a

theorem process_eq (hn : 2 ≤ n) (s : Space n L) (a : Port.Tape n L R) (I : Input n) :
    Register.process hn L R a I = preprocess hn L R a I := timed_eq s _ _ _ _ le_rfl

open Classical in
theorem draw_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fits L (bits n L R) ∧ (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ I : Input n,
      (∀ t, Register.process hn L R t I = preprocess hn L R t I) ∧
      (univ.filter fun t => ¬Meter.success I ε (allowance n L R)
        (Register.process hn L R t I)).card * n^95 ≤ Fintype.card (Port.Tape n L R) := by
  intro L R
  have h : Limits n L R := limits_for hn ep
  obtain ⟨_,_,price,all⟩ := scalar_oracle hn ep es
  refine ⟨(tape_cap h).2.2,price,fun I => ⟨fun t => process_eq hn (space h) t I,?_⟩⟩
  simp only [process_eq hn (space h)]
  exact (all I).2

end Spanning.Memory.Register
