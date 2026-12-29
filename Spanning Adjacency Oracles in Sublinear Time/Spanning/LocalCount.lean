import Spanning.CPULoop

namespace Spanning.Memory.CPU
open Sampling Sampling.Machine Random Finset
variable {n L R : ℕ}

def evaluate (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  let p := execute I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  Meter.run I p (15*n+12+first.steps) a

theorem evaluation (hn : 2 ≤ n) (large : n ≤ 2^L) (a : Port.Tape n L R) (I : Input n) :
    (evaluate hn L R a I).1 = (Meter.counted hn L R a I).1 ∧
    (evaluate hn L R a I).2 ≤ rate L*(Meter.counted hn L R a I).2 := by
  let o := Port.canonical hn
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le large
  obtain ⟨eq,c⟩ := rebuild_spec (blank o.base) I.degree o 0 small hn
  have h := pay_execute I.degree small hn o R (L*99) (n+L) 0 (startLive o I.degree)
    RAM.nilHeap 0 (2*n) (verticesTried n L R)
  change (rebuild L (blank (Port.canonical hn).base) I.degree (Port.canonical hn) 0).val = startLive (Port.canonical hn) I.degree at eq
  simp only [evaluate,Meter.counted,eq]
  dsimp only [o] at h c
  constructor
  · rw [Meter.output,Meter.output,h.same_port]
  · apply h.run_le
    unfold rate reserve
    nlinarith

variable {K : Type} [Field K] [LinearOrder K]

theorem transfer_good (hn : 2 ≤ n) (large : n ≤ 2^L) (a : Port.Tape n L R)
    (I : Input n) (ε : K) {M : ℕ} (h : Meter.success I ε M (Meter.counted hn L R a I)) :
    Meter.success I ε (rate L*M) (evaluate hn L R a I) := by
  obtain ⟨e,c⟩ := evaluation hn large a I
  exact ⟨e.symm ▸ h.1,c.trans (Nat.mul_le_mul_left _ h.2.1),
    fun x ok => h.2.2 x (e.symm.trans ok)⟩

variable [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

open Classical in
theorem local_count (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    let M := rate L*(2*envelope n L R)
    (M : K) ≤ 82176000*n*(L:K)^5/ε ∧
    ∀ I : Input n,
      (univ.filter fun a => ¬ Meter.success I ε M (evaluate hn L R a I)).card * n^95 ≤
        Fintype.card (Port.Tape n L R) := by
  classical
  intro L R M
  have t := Meter.joint_count hn ep es
  constructor
  · have lp : 0 < L := Nat.clog_pos (by decide) hn
    have mul : (rate L:K) ≤ 321*(L:K) := by
      have h : rate L ≤ 321*L := by unfold rate reserve; omega
      exact_mod_cast h
    dsimp only [M]
    rw [Nat.cast_mul]
    apply (mul_le_mul mul t.1 (Nat.cast_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  · intro I
    apply le_trans _ (t.2 I).2
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro a ha
    obtain ⟨legal,no⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨legal,fun h =>
      no (transfer_good hn (Nat.le_pow_clog (by decide) _) a I ε h)⟩

end Spanning.Memory.CPU
