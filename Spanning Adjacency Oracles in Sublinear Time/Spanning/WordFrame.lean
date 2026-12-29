import Spanning.WordMove

namespace Spanning.Memory.Bounds
open Sampling Sampling.Machine Random CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

/-- Every recursive frame stores array indices and loop bounds in words
of 30+8L bits. Counters measuring the execution are observations only. -/
structure Frame (a : Live (Vertex n)) (H : RAM.Heap) (b L R f : ℕ) : Prop where
  scalars : Fits L n ∧ Fits L L ∧ Fits L R ∧ Fits L b ∧ Fits L f
  batch : Fits L (State.lengthAt R (L*99) b)
  lists : Fits L a.table.mem.last ∧ Fits L H.top
  metadata : ∀ x, Fits L (a.table.head x) ∧ Fits L (a.table.count x)
  pointers : ∀ p, Fits L (a.table.mem.tail p) ∧ Fits L (H.cells p).left ∧ Fits L (H.cells p).right
  rows : ∀ i, Fits L (a.index i).count ∧ Fits L (a.index i).weight ∧
    ∀ x, Fits L ((a.index i).pos x)
  headers : ∀ t k, k ≤ L → Fits L (header a.index t k).val.mass

theorem frame_ok (h : Limits n L R) (z : Safe a H b L f) : Frame a H b L R f := by
  have s := space h
  have le : f ≤ n+L := by
    by_contra! bad
    have v := z.nodes
    have y := Nat.mul_le_mul_right (height n+1) bad
    rw [Nat.succ_mul] at y
    omega
  obtain ⟨last,top,ptr,info⟩ := fields z s
  obtain ⟨_,r,_,cap⟩ := batches_cap h z.stage
  have l := smaller s.total (Nat.le_add_left L n)
  have m := within h
  have p := z.live.rows
  exact ⟨⟨m.1,l,r,smaller l z.stage,smaller s.total le⟩,cap,⟨last,top⟩,info,ptr,
    fun i => ⟨smaller m.1 (p.counts i),smaller m.2 (p.weights i),
      fun x => smaller m.1 (p.positions i x).le⟩,fun t _ le => prefix_cap z s t le⟩

noncomputable def guardedRun (hn : 2 ≤ n) (L R : ℕ) (trap : Meter n (Result n))
    (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  let p := guarded trap I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  CPU.timed I p (15*n+12+first.steps) a

theorem guardedRun_eq (hn : 2 ≤ n) (h : Limits n L R) (trap : Meter n (Result n))
    (a : Port.Tape n L R) (I : Input n) :
    guardedRun hn L R trap a I = preprocess hn L R a I := by
  have large := h.basic.2.2.1
  let o := Port.canonical hn
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le large
  have eq := (rebuild_spec (blank o.base) I.degree o 0 small hn).1
  change (rebuild L (blank (Port.canonical hn).base) I.degree (Port.canonical hn) 0).val =
    startLive (Port.canonical hn) I.degree at eq
  simp only [guardedRun,preprocess,eq]
  rw [untrapped I hn large trap (Port.canonical hn) R (L*99) _ _ _ _ _ _ _
    (first_cells hn I (Port.canonical hn) L)]

end Spanning.Memory.Bounds
