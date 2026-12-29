import Spanning.FiniteDriver

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def wordProgram (hn : 2 ≤ n) (L R : ℕ) (I : Input n) :=
  let o := Port.canonical hn
  let first := resetSlots L (blank o.base) I.degree o 0
  driver I.degree o L R (n+L) 0 first.val RAM.nilHeap 0 (2*n) (verticesTried n L R)

theorem word_program (I : Input n) (hn : 2 ≤ n) (h : Limits n L R) :
    Twin (wordProgram hn L R I) (program hn L R I) := by
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  let o := Port.canonical hn
  have eq := (rebuild_spec (blank o.base) I.degree o 0 small hn).1
  change (rebuild L (blank (Port.canonical hn).base) I.degree (Port.canonical hn) 0).val =
    startLive (Port.canonical hn) I.degree at eq
  simp only [program,wordProgram,Register.start_eq h,eq]
  exact same_driver I h _ _ _ _ _ _ _ _ (first_cells hn I (Port.canonical hn) L)

def wordRun (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := resetSlots L (blank o.base) I.degree o 0
  let p := driver I.degree o L R (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  Register.direct L I p (15*n+12+first.steps) a

theorem wordRun_eq (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n) :
    wordRun hn L R a I = preprocess hn L R a I := 
by
  change direct L I (wordProgram hn L R I)
    (15*n+12+(resetSlots L (blank (Port.canonical hn).base) I.degree (Port.canonical hn) 0).steps) a = _
  rw [Register.start_eq h]
  exact (word_program I hn h).refines (space h) I _ a le_rfl (legal_program I hn h)

open Classical in
theorem word_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fits L (bits n L R) ∧ (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ I : Input n, Legal I L (wordProgram hn L R I) ∧
      (∀ t, wordRun hn L R t I = preprocess hn L R t I) ∧
      (univ.filter fun t => ¬Meter.success I ε (allowance n L R)
        (wordRun hn L R t I)).card * n^95 ≤ Fintype.card (Port.Tape n L R) := by
  intro L R
  have h : Limits n L R := limits_for hn ep
  obtain ⟨_,_,price,all⟩ := scalar_oracle hn ep es
  refine ⟨(tape_cap h).2.2,price,fun I => ⟨(word_program I hn h).preserves (legal_program I hn h),fun t => wordRun_eq hn h t I,?_⟩⟩
  simp only [wordRun_eq hn h]
  exact (all I).2

end Spanning.Memory.Register
