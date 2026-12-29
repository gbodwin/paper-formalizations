import Spanning.PayHelper
import Spanning.CPUHeader

namespace Spanning.Memory.CPU
open Sampling Random
variable {n L : ℕ} {A : Type}

theorem both {C r : ℕ} (P : Prop) [Decidable P] {a b c d : Meter n A}
    (one : Pays C a c r) (two : Pays C b d r) :
    Pays C (if P then a else b) (if P then c else d) r := by
  split
  · exact one
  · exact two

def reserve (L : ℕ) := 32*L+128
def rate (L : ℕ) := 2*reserve L+1

/-- Count a comparison and branch for the positive bound. After
drawing, repeat the header scan and read the optional bucket register. -/
def chooseRow (a : Live (Vertex n)) (L : ℕ) (next : ℕ → Meter n A) :=
  let h := header a.index 0 L
  Meter.visit (h.steps+2) (Meter.toss h.val.mass fun ticket =>
    let z := header a.index ticket L
    Meter.visit (z.steps+2) (next (z.val.bucket.getD 0)))

theorem pay_row (a : Live (Vertex n)) {f g : ℕ → Meter n A}
    (ok : ∀ i, Pays (rate L) (f i) (g i) (reserve L)) :
    Pays (rate L) (chooseRow a L f) (Meter.bin (view a) L g) (16*L+16) := by
  simp only [chooseRow,(header_spec _ _ _).1,(header_spec _ _ _).2,Meter.bin]
  refine .spend _ (k := 0) (by omega) ?_
  apply Pays.coin_pair _ (t := 2*reserve L) (by unfold rate; omega)
  intro i
  exact .spend _ (by unfold reserve; omega) (ok _)

/-- Count selected-row control and rejection. Each list response is
canonicalized, then its multiplicity is computed from both endpoints. -/
def attemptRow (a : Live (Vertex n)) (d : Vertex n → ℕ) (b i : ℕ)
    (next : Edge n → Meter n A) (again restart : Meter n A) : Meter n A :=
  let nSlots := load (fun j => (a.index j).count) i
  .visit (nSlots.steps+2) (Meter.toss nSlots.val fun j =>
    let offset := address n i j
    let v := load (a.index i).slot j
    let top := load d v.val
    .visit (offset.steps+v.steps+top.steps+4) (Meter.toss (2^(i+1)) fun z =>
      .visit 2 (if z < top.val then
        .visit 2 (Meter.item v.val top.val fun e =>
          let w := multiplicity a (2^b) (2^(b+1)) e
          .visit (w.steps+7) (Meter.toss w.val fun k =>
            .visit 2 (if k < 1 then next e else restart)))
        else again)))

theorem pay_attempt (a : Live (Vertex n)) (d : Vertex n → ℕ) (b i : ℕ)
    {f g : Edge n → Meter n A} {u v w z : Meter n A}
    (ok : ∀ e, Pays (rate L) (f e) (g e) (reserve L+32))
    (retry : Pays (rate L) u v (reserve L))
    (restart : Pays (rate L) w z (reserve L)) :
    Pays (rate L) (attemptRow a d b i f u w)
      (Meter.trial d (view a) b i g v z) (reserve L-3) := by
  simp only [attemptRow,Meter.trial,load,address,view,(multiplicity_spec _ _ _).1,
    (multiplicity_spec _ _ _).2]
  refine .spend _ (k := 0) (by unfold reserve; omega) ?_
  apply Pays.coin_pair _ (t := 2*reserve L) (by unfold rate; omega)
  intro j
  refine .spend _ (k := 0) (by unfold reserve; omega) ?_
  apply Pays.coin_pair _ (t := 2*reserve L) (by unfold rate; omega)
  intro t
  refine .spend _ (k := reserve L+2) (by unfold reserve; omega) ?_
  apply both (t < d ((a.index i).slot j))
  · refine .spend _ (k := 0) (by omega) ?_
    apply Pays.list_pair _ _ (t := 2*reserve L) (by unfold rate; omega)
    intro e
    refine .spend _ (k := 0) (by unfold reserve; omega) ?_
    apply Pays.coin_pair _ (t := 2*reserve L) (by unfold rate; omega)
    intro k
    refine .spend _ (k := reserve L+32) (by unfold reserve; omega) ?_
    apply both (k < 1)
    · exact ok e
    · exact restart.relax (by omega)
  · exact retry.relax (by omega)

end Spanning.Memory.CPU
