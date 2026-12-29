import Spanning.Preprocess

namespace Spanning.Memory.CPU
open Sampling Sampling.Machine Random RAM Finset
variable {n L R : ℕ}

theorem same_result (hn : 2 ≤ n) (lp : 0 < L) (large : n ≤ 2^L)
    (a : Port.Tape n L R) (I : Input n) :
    (preprocess hn L R a I).1 = ((Port.protocol hn L R a).run I).1 := by
  rw [(preprocess_spec hn lp a I).1,(evaluation hn large a I).1,Meter.counted_eq,fast_eq]

variable {K : Type} [Field K] [LinearOrder K]

theorem priced_good (hn : 2 ≤ n) (lp : 0 < L)
    (a : Port.Tape n L R) (I : Input n) (ε : K)
    (h : Meter.success I ε (rate L*(2*envelope n L R)) (evaluate hn L R a I)) :
    Meter.success I ε (allowance n L R) (preprocess hn L R a I) := by
  obtain ⟨e,c⟩ := preprocess_spec hn lp a I
  exact ⟨e.symm ▸ h.1,c.trans (Nat.add_le_add_right h.2.1 _),
    fun x ok => h.2.2 x (e.symm.trans ok)⟩

variable [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

open Classical in
/-- Section 2 on a scalar unit-cost machine. The initial accuracy and
height parameters are supplied to the machine. Finite word size in the
preprocessor is a separate obligation from the scalar operation bound. -/
theorem scalar_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Fintype.card (Port.Tape n L R) = 2^(bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ I : Input n,
      (∀ a, (preprocess hn L R a I).1 = ((Port.protocol hn L R a).run I).1 ∧
        ((Port.protocol hn L R a).run I).2 ≤ Port.depth n L R+n ∧
        ∀ x, (preprocess hn L R a I).1 = some x → Readable x.code) ∧
      (univ.filter fun a => ¬Meter.success I ε (allowance n L R)
        (preprocess hn L R a I)).card * n^95 ≤ Fintype.card (Port.Tape n L R) := by
  classical
  intro L R
  obtain ⟨c,b,_,p⟩ := main_probe_bound hn ep es
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  refine ⟨c,b,price_bound hn ep es,fun I => ⟨?_,?_⟩⟩
  · intro a
    have eq := same_result hn lp (Nat.le_pow_clog (by decide) n) a I
    exact ⟨eq,((p I).1 a).1,fun x h => ((p I).1 a).2 x (eq.symm.trans h)⟩
  · apply le_trans _ ((local_count hn ep es).2 I)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    obtain ⟨leg,no⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨leg,fun h => no (priced_good hn lp a I ε h)⟩

end Spanning.Memory.CPU
