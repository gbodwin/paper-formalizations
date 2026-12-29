import Spanning.Tally
import Spanning.Streaming

namespace Spanning.Memory
open Random Random.Port Sampling Sampling.Machine
variable {n L R : ℕ}

def charged (hn : 2 ≤ n) (L R : ℕ) (a : Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  tally I a (streaming I.degree o L R (L*99) (n+L) 0
    (startLive o I.degree) RAM.nilHeap 0 (2*n) (verticesTried n L R))

theorem charge_eq (hn : 2 ≤ n) (lp : 0 < L) (a : Tape n L R) (I : Input n) :
    (charged hn L R a I).1 = ((fast hn L R a).run I).1 ∧
    (charged hn L R a I).2 ≤ 5 * bits n L R := by
  simp only [charged,fast,degrees_eq]
  obtain ⟨e,c⟩ := tally_eq I a (streaming I.degree (Port.canonical hn) L R (L*99) (n+L) 0
    (startLive (Port.canonical hn) I.degree) RAM.nilHeap 0 (2*n) (verticesTried n L R))
  refine ⟨e,c.trans ?_⟩
  have bound : (L+L)+128*L*(3*(L+L)+2) ≤ 5*((L+L)*(128*L)) := by
    nlinarith [Nat.mul_le_mul_left L lp]
  unfold Random.bits
  change depth n L R * _ ≤ 5*(depth n L R * ((L+L)*(128*L)))
  rw [Nat.mul_left_comm 5]
  exact Nat.mul_le_mul_left _ bound

theorem charge_field {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] {ε : K} (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    ∀ a : Tape n L R, ∀ I : Input n,
      ((charged hn L R a I).2 : K) ≤ 163840000*n*(L:K)^6/ε := by
  intro L R a I
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have up : ((charged hn L R a I).2 : K) ≤ 5*(bits n L R : K) := by
    exact_mod_cast (charge_eq hn lp a I).2
  apply up.trans
  exact (mul_le_mul_of_nonneg_left (bits_le hn ep es) (by norm_num : (0:K) ≤ 5)).trans
    (le_of_eq (by dsimp [L]; ring))

end Spanning.Memory
