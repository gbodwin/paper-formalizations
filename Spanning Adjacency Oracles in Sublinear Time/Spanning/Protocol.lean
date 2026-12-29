import Spanning.PortTree
import Spanning.PortMachine
import Spanning.BitOracle

namespace Spanning.Random.Port
open Sampling Sampling.Machine State
variable {n : ℕ}

def depth (n L R : ℕ) := 5*verticesTried n L R+1
abbrev Tape (n L R : ℕ) := Seed (128*L) (L+L) (depth n L R)

theorem tape_card (n L R : ℕ) :
    Fintype.card (Tape n L R) = 2^(bits n L R) := by
  simp only [Tape,Seed,Rect,Block,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← pow_mul,← pow_mul,bits,depth]
  congr 1
  ring

/-- This tree is constructed from n, the two integer parameters and
the tape alone. No graph, incidence order or degree vector is supplied. -/
def protocol (hn : 2 ≤ n) (L R : ℕ) (a : Tape n L R) :=
  let o := canonical hn
  degrees fun d => tree a (build d o L R (L*99) (n+L) 0 (beginState d o)
    RAM.nilHeap 0 (2*n) (verticesTried n L R))

theorem probe_bound (hn : 2 ≤ n) (L R : ℕ) (a : Tape n L R) (I : Input n) :
    ((protocol hn L R a).run I).2 ≤ depth n L R+n := by
  have h := Tree.cost I (protocol hn L R a)
  exact h.trans (le_of_eq (congrArg (depth n L R + ·) List.length_finRange))

theorem protocol_eq (hn : 2 ≤ n) (L R : ℕ) (a : Tape n L R) (I : Input n) :
    let o := canonical hn
    ((protocol hn L R a).run I).1 =
      fixed a (execute I o L R (L*99) (n+L) 0 (init I o)
        RAM.nilHeap 0 (2*n) (verticesTried n L R)) := by
  simp only [protocol,degrees_eq,tree_eq,build_eq]
  rfl

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

theorem probe_size (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    ((depth n L R+n : ℕ) : K) ≤ 128000*n*(L:K)^4/ε := by
  intro L R
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have before : n+1 ≤ (n+L)*L := (show n+1 ≤ n+L by omega).trans
    (Nat.le_mul_of_pos_right _ lp)
  have x : 5*verticesTried n L R ≤ verticesTried n L R*(2*L+5) := by
    rw [Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  have alloc : depth n L R+n ≤ envelope n L R := by
    unfold envelope depth
    omega
  obtain ⟨p,s⟩ := resolution_range hn ep es
  exact (Nat.cast_le.mpr alloc).trans ((envelope_field hn p s).trans
    (div_le_div_of_nonneg_left (by positivity) ep (le_max_left ..)))

theorem probe_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let D := drawsBound n L R (L*99)
    let U := changesBound n L
    let B := (n+L)*(height n+1)
    Fintype.card (Tape n L R) = 2^(bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    ((depth n L R+n : ℕ) : K) ≤ 128000*n*(L:K)^4/ε ∧
    ∀ I : Input n,
      (∀ a, ((protocol hn L R a).run I).2 ≤ depth n L R+n) ∧
      average (fun a => loss I ε D U B ((protocol hn L R a).run I).1) *
        ((n^95:ℕ) : ℚ) ≤ 1 := by
  intro L R D U B
  refine ⟨tape_card ..,bits_le hn ep es,probe_size hn ep es,?_⟩
  intro I
  refine ⟨fun a => probe_bound hn L R a I,?_⟩
  obtain ⟨_,_,_,_,b,p⟩ := fair_oracle I (canonical hn) hn ep es
  simp only [protocol_eq]
  have eq := fixed_law (128*L) (loss I ε D U B) rfl b
  exact (congrArg (fun z : ℚ => z*((n^95:ℕ):ℚ)) eq).le.trans p

end Spanning.Random.Port
