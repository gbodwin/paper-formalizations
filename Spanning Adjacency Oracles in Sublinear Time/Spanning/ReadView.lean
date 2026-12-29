import Spanning.Live
import Spanning.PortMachine

namespace Spanning.Memory
open Sampling Sampling.Machine Random
variable {n : ℕ} {a : Live (Vertex n)} {m : Machine n} {A : Type}

/-- A read-only projection for the sampler. Neither the historical lists
nor the saved-edge trie is needed until the machine commits a merge. -/
def view (a : Live (Vertex n)) : Machine n :=
  ⟨⟨a.names,fun i => ⟨[],a.table.count i⟩,a.index⟩,.zero⟩

theorem same_scan (h : Models a m.store) (b : ℕ) {k : ℕ} (w : Fin k → Edge n) :
    (view a).scanTape b w = m.scanTape b w := by
  simp only [Machine.scanTape,view,useful,h.1,(h.2.1 _).2.2]

theorem same_ends (h : Models a m.store) (b : ℕ) (e : Edge n) :
    countEnds (view a) b e = countEnds m b e := by
  simp only [countEnds,view,current,h.1,(h.2.1 _).2.2]

theorem same_mass (h : Models a m.store) (L : ℕ) :
    (view a).massAt L = m.massAt L := by
  simp only [massAt,view,h.2.2]

theorem same_bin (h : Models a m.store) (L : ℕ) (next : ℕ → Port n A) :
    Port.bin (view a) L next = Port.bin m L next := by
  rw [Port.bin,Port.bin,same_mass h]
  simp only [readBin,view,h.2.2]

theorem same_trial (h : Models a m.store) (d : Vertex n → ℕ) (b i : ℕ)
    (next : Edge n → Port n A) (again restart : Port n A) :
    Port.trial d (view a) b i next again restart =
      Port.trial d m b i next again restart := by
  have idx : (view a).store.index = m.store.index := h.2.2
  simp only [Port.trial,idx,same_ends h]

theorem same_at (h : Models a m.store) (d : Vertex n → ℕ) (b L : ℕ)
    (next : Edge n → ℕ → Port n A) (t : ℕ) :
    Port.atBin d (view a) b L next t = Port.atBin d m b L next t := by
  induction t with
  | zero => funext i; rfl
  | succ k ih =>
    funext i
    rw [Port.atBin,Port.atBin,ih,same_trial h,same_bin h]

theorem same_sample (h : Models a m.store) (d : Vertex n → ℕ) (b L k : ℕ)
    (next : (Fin k → Edge n) → ℕ → Port n A) (t : ℕ) :
    Port.sample d (view a) b L k next t = Port.sample d m b L k next t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Port.sample,Port.sample,same_bin h,same_at h]
    have f (k' : (Fin k → Edge n) → ℕ → Port n A) :
        Port.sample d (view a) b L k k' = Port.sample d m b L k k' := funext (ih k')
    simp only [f]

end Spanning.Memory
