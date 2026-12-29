import Spanning.InitialOracle

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset RAM
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

open Classical in
/-- Upper bound in the charged scalar model, including a fixed-tape
graph-independent probe tree and a simultaneous adjacency guarantee.
The parameters n, L and R are supplied in words. -/
theorem physical_upper (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    let T := Port.Tape n L R
    Limits n L R ∧ Bounds.Fits L (bits n L R) ∧
    Fintype.card T = 2^(bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    ((Port.depth n L R+n : ℕ) : K) ≤ 128000*n*(L:K)^4/ε ∧
    (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    Space n L ∧
    (∀ (t : Live (Vertex n)) H b f, Bounds.Safe t H b L f → Frame t H b L R f) ∧
    ∀ (I : Input n) (init : Initial n L) (old : Banks n L),
      Legal I L (startPass hn R init old I).1 ∧
      (∀ a : T, (physicalRun hn R init old a I).1 = ((Port.protocol hn L R a).run I).1 ∧
        ((Port.protocol hn L R a).run I).2 ≤ Port.depth n L R+n ∧
        ∀ x, (physicalRun hn R init old a I).1 = some x → Readable x.code) ∧
      (univ.filter fun a : T =>
        let y := physicalRun hn R init old a I
        ¬(y.2 ≤ allowance n L R ∧
          ∃ x G, y.1 = some x ∧ Readable x.code ∧ Spans I.graph G ∧
            (G.card : K) ≤ (1+ε)*n ∧
            (∀ u v, ordinaryAnswer x.code I u v = true ↔ key u v ∈ G) ∧
            (∀ u v, key u v ∈ I.graph → (answer x.code u v = true ↔ key u v ∈ G)))).card *
              n^95 ≤ Fintype.card T := by
  intro L R T
  obtain ⟨_,t,c,b,pr,time,all⟩ := spanning hn ep es
  have h : Limits n L R := limits_for hn ep
  refine ⟨h,t,c,b,pr,time,space h,fun _ _ _ _ z => frame_ok h z,fun I init old => ?_⟩
  constructor
  · rw [startPass_eq hn h]
    exact (banks_program I hn h).preserves (legal_program I hn h)
  · simp only [physical_eq hn h,banksRun_eq hn h,← wordRun_eq hn h]
    exact (all I).2

end Spanning.Memory.Register
