import Spanning.FiniteBankDriver
import Spanning.FiniteLocal

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Steps
variable {n L R : ℕ}

def banksProgram (hn : 2 ≤ n) (L R : ℕ) (I : Input n) :=
  let o := Port.canonical hn
  let first := refillCells L (blank o.base) I.degree o 0
  banksDriver I.degree o L R (n+L) 0 first RAM.nilHeap 0 (2*n) (verticesTried n L R)

theorem banks_program (I : Input n) (hn : 2 ≤ n) (h : Limits n L R) :
    Twin (banksProgram hn L R I) (program hn L R I) := by
  let o := Port.canonical hn
  have tag : Tags L (blank o.base) := fun _ => small L
  unfold banksProgram program
  apply banks_driver I h
  · rw [refill_view h tag I o (Nat.zero_le _),Register.start_eq h]
  · have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
    rw [(rebuild_spec _ _ _ _ d hn).1]
    exact first_cells hn I o L

def banksRun (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let c := resetCost L (blank o.base) I.degree o 0
  Register.direct L I (banksProgram hn L R I) (15*n+12+c) a

theorem banksRun_eq (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n) :
    banksRun hn L R a I = preprocess hn L R a I := by
  simp only [banksRun,reset_cost,Register.start_eq h]
  exact (banks_program I hn h).refines (space h) I _ a le_rfl (legal_program I hn h)

def banksStart (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let c := resetCost L (blank o.base) I.degree o 0
  delay (15*n+12+c) fun _ => trace L I (banksProgram hn L R I) a

theorem banks_start (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n) :
    banksStart hn L R a I = boot hn L R a I := by
  simp only [banksStart,reset_cost,Register.start_eq h,boot,same_trace (banks_program I hn h)
    I (space h) (legal_program I hn h) a le_rfl]
  rfl

end Spanning.Memory.Register
