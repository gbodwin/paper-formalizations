import Spanning.InitialDecode
import Spanning.InitialReset

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ}

/-- Initial memory contents are arbitrary. The program obtains every
degree from a degree request and uses the resulting cache thereafter. -/
def setup (o : Order n) (R : ℕ) (old : Banks n L) (pass : CPU.Task (Initial n L)) :=
  let d := loaded pass.val
  let a := initialState o.base pass.val
  let t := refresh old a d o 0
  let c := pass.steps + resetCost L a d o 0
  let p := banksDriver d o L R (n+L) 0 t.val RAM.nilHeap 0 (2*n) (verticesTried n L R)
  (p,c)

def startPass (hn : 2 ≤ n) (R : ℕ) (a : Initial n L) (old : Banks n L) (I : Input n) :=
  setup (Port.canonical hn) R old ((degreePass (List.finRange n) a 0).run I).1

theorem startPass_eq (hn : 2 ≤ n) (h : Limits n L R) (a : Initial n L) (old : Banks n L)
    (I : Input n) :
    let o := Port.canonical hn
    startPass hn R a old I = (banksProgram hn L R I,15*n+12+resetCost L (blank o.base) I.degree o 0) := by
  intro o
  obtain ⟨e,d,c,_⟩ := init_loaded h I (Port.canonical hn).base a
  simp only [startPass,setup,e,d,c,(refresh_ok h old _ _ _ _).1,banksProgram]
  rfl

def physicalRun (hn : 2 ≤ n) (R : ℕ) (a : Initial n L) (old : Banks n L)
    (x : Port.Tape n L R) (I : Input n) :=
  let p := startPass hn R a old I
  direct L I p.1 p.2 x

theorem physical_eq (hn : 2 ≤ n) (h : Limits n L R) (a : Initial n L) (old : Banks n L)
    (x : Port.Tape n L R) (I : Input n) :
    physicalRun hn R a old x I = banksRun hn L R x I := by
  rw [physicalRun,startPass_eq hn h]
  rfl

def physicalStart (hn : 2 ≤ n) (R : ℕ) (a : Initial n L) (old : Banks n L)
    (x : Port.Tape n L R) (I : Input n) :=
  let p := startPass hn R a old I
  Steps.delay p.2 fun _ => trace L I p.1 x

theorem physical_start (hn : 2 ≤ n) (h : Limits n L R) (a : Initial n L) (old : Banks n L)
    (x : Port.Tape n L R) (I : Input n) :
    physicalStart hn R a old x I = banksStart hn L R x I := by
  rw [physicalStart,startPass_eq hn h]
  rfl

end Spanning.Memory.Register
