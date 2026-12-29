import Spanning.Streaming
import Spanning.QueryOracle

namespace Spanning.Memory
open Random Random.Port Sampling Sampling.Machine State Finset RAM
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

open Classical in
theorem streaming_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    Fintype.card (Tape n L R) = 2^(bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    ((depth n L R+n : ℕ) : K) ≤ 128000*n*(L:K)^4/ε ∧
    ∀ I : Input n,
      (∀ a, let y := (fast hn L R a).run I
            y.2 ≤ depth n L R+n ∧ ∀ x, y.1 = some x → Readable x.code) ∧
      (univ.filter fun a => ¬Matches I ε ((fast hn L R a).run I).1).card * n^95 ≤
        Fintype.card (Tape n L R) := by
  have eq : fast hn = Port.protocol hn := by
    funext L R a
    exact fast_eq hn L R a
  rw [eq]
  exact main_probe_bound hn ep es

end Spanning.Memory
