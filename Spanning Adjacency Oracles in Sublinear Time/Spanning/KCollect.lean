import Spanning.KOp

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds Random Finset
variable {n L R f m k : ℕ} {A : Type} {I : Input n} {a : Frame n L} {o : Order n}
  {s : State (Vertex n)} {M : Machine n}

def drawCost (L : ℕ) := coinCost L+(19000000*L^3+8)

theorem block_card (L : ℕ) : Fintype.card (CertRead.Block L) = 2^coinCost L := by
  simp only [CertRead.Block,Single.Coins,Seed,Rect,Random.Block,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,← pow_mul,coinCost]
  congr 1
  ring

theorem sampled (h : Limits n L R) (yes : a.b < L)
    (z : Built I o a.b f a.cells a.heap M s) (x : CertRead.Block L) {e : Edge n}
    (ok : (sample a o.base I x).1 = some e) : e ∈ State.pool I.graph s a.b := by
  have r : Register.Represents (Register.view o.base a.cells).index a.cells.rows := Register.decode_rep _ _
  change (Single.run a.cells.rows (Register.view o.base a.cells) I a.b (128*L) x).1 = some e at ok
  simp only [Single.run_eq h z.safe yes r,Single.outcome z.model] at ok
  exact Single.inside_fixed (Single.inside_source z.valid h.basic.2.2.1 _) _ ok

theorem collect_time (h : Limits n L R) (yes : a.b < L)
    (z : Built I o a.b f a.cells a.heap M s) (live : (State.pool I.graph s a.b).Nonempty)
    {next : (Fin m → Edge n) → Op L A}
    (tail : ∀ w ∈ tapes (State.pool I.graph s a.b) m, FitsTime L A (next w) k) :
    FitsTime L A (collect a o.base I m next) (m*drawCost L+k) := by
  induction m with
  | zero =>
    simp only [collect,Nat.zero_mul,zero_add]
    exact tail _ (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i)
  | succ m ih =>
    rw [collect,Nat.succ_mul]
    refine FitsTime.weaken (FitsTime.flip (k := (19000000*L^3+8)+(m*drawCost L+k)) ?_)
      (by unfold drawCost; omega)
    intro x
    have u : (sample a o.base I x).2 ≤ 19000000*L^3 :=
      (Single.one_sample h z.safe yes (Register.decode_rep _ _) z.model z.valid live).2.1 x
    refine FitsTime.weaken (FitsTime.pay (k := m*drawCost L+k) ?_) (by omega)
    cases eq : (sample a o.base I x).1 with
      | none => exact .fail _
      | some e =>
        apply ih
        intro w hw
        exact tail _ (Lottery.in_tape.mpr ⟨sampled h yes z x eq,hw⟩)

end Spanning.CertRead
