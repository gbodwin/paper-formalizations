import Spanning.FiniteComplete
import Spanning.ClockLimit

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset RAM
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

open Classical in
/-- Upper bound in the charged scalar model, including a fixed-tape
graph-independent probe tree and a simultaneous adjacency guarantee.
The parameters n, L and R are supplied in words. -/
theorem spanning (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    let T := Port.Tape n L R
    Limits n L R ∧ Bounds.Fits L (bits n L R) ∧
    Fintype.card T = 2^(bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    ((Port.depth n L R+n : ℕ) : K) ≤ 128000*n*(L:K)^4/ε ∧
    (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ I : Input n, Legal I L (wordProgram hn L R I) ∧
      (∀ a : T, (wordRun hn L R a I).1 = ((Port.protocol hn L R a).run I).1 ∧
        ((Port.protocol hn L R a).run I).2 ≤ Port.depth n L R+n ∧
        ∀ x, (wordRun hn L R a I).1 = some x → Readable x.code) ∧
      (univ.filter fun a : T =>
        let y := wordRun hn L R a I
        ¬(y.2 ≤ allowance n L R ∧
          ∃ x G, y.1 = some x ∧ Readable x.code ∧ Spans I.graph G ∧
            (G.card : K) ≤ (1+ε)*n ∧
            (∀ u v, ordinaryAnswer x.code I u v = true ↔ key u v ∈ G) ∧
            (∀ u v, key u v ∈ I.graph → (answer x.code u v = true ↔ key u v ∈ G)))).card *
              n^95 ≤ Fintype.card T := by
  classical
  intro L R T
  obtain ⟨t,price,ok⟩ := word_oracle hn ep es
  obtain ⟨c,b,_,all⟩ := scalar_oracle hn ep es
  have h : Limits n L R := limits_for hn ep
  refine ⟨h,t,c,b,(main_probe_bound hn ep es).2.2.1,price,fun I => ⟨(ok I).1,?_,?_⟩⟩
  · intro a
    rw [wordRun_eq hn h]
    exact (all I).1 a
  · apply le_trans _ (ok I).2.2
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    obtain ⟨mem,bad⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem,?_⟩
    rintro ⟨⟨x,G,e,s,z,f,g⟩,u,r⟩
    exact bad ⟨u,x,G,e,r x e,s,z,f,g⟩

end Spanning.Memory.Register
