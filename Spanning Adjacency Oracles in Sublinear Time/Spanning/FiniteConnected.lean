import Spanning.FiniteOuter

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def rowsProgram (hn : 2 ≤ n) (L R : ℕ) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  loop I.degree o L R (n+L) 0 first.val RAM.nilHeap 0 (2*n) (verticesTried n L R)

theorem rows_program (I : Input n) (hn : 2 ≤ n) (h : Limits n L R) :
    Twin (rowsProgram hn L R I) (program hn L R I) := by
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  let o := Port.canonical hn
  have eq := (rebuild_spec (blank o.base) I.degree o 0 small hn).1
  change (rebuild L (blank (Port.canonical hn).base) I.degree (Port.canonical hn) 0).val =
    startLive (Port.canonical hn) I.degree at eq
  simp only [program,rowsProgram,eq]
  exact same_loop I h _ _ _ _ _ _ _ _ (first_cells hn I (Port.canonical hn) L)

def rowRun (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  let p := loop I.degree o L R (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  Register.direct L I p (15*n+12+first.steps) a

theorem rowRun_eq (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n) :
    rowRun hn L R a I = preprocess hn L R a I := 
  (rows_program I hn h).refines (space h) I _ a le_rfl (legal_program I hn h)

open Classical in
theorem sampling_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fits L (bits n L R) ∧ (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ I : Input n, Legal I L (rowsProgram hn L R I) ∧
      (∀ t, rowRun hn L R t I = preprocess hn L R t I) ∧
      (univ.filter fun t => ¬Meter.success I ε (allowance n L R)
        (rowRun hn L R t I)).card * n^95 ≤ Fintype.card (Port.Tape n L R) := by
  intro L R
  have h : Limits n L R := limits_for hn ep
  obtain ⟨_,_,price,all⟩ := scalar_oracle hn ep es
  refine ⟨(tape_cap h).2.2,price,fun I => ⟨(rows_program I hn h).preserves (legal_program I hn h),fun t => rowRun_eq hn h t I,?_⟩⟩
  simp only [rowRun_eq hn h]
  exact (all I).2

end Spanning.Memory.Register
