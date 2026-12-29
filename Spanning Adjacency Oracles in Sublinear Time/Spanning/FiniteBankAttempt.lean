import Spanning.FiniteBankHead

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {A : Type} {B : Banks n L}

def bankAttempt (B : Banks n L) (a : Live (Vertex n)) (d : Vertex n → ℕ) (b i : ℕ)
    (next : Edge n → Meter n A) (again restart : Meter n A) : Meter n A :=
  let slots := B.count (enc L i)
  .visit 3 (Meter.toss slots.val fun j =>
    let v := B.atSlot (offset n (enc L i) (enc L j))
    let top := enc L (d v)
    .visit 8 (Meter.toss (hi L i).val fun k =>
      .visit 2 (if k < top.val then
        .visit 2 (Meter.item v top.val fun e =>
          .visit 20 (Meter.toss (mult a b L e).val fun y =>
            .visit 2 (if y < 1 then next e else restart)))
        else again)))

theorem same_bank_attempt (lim : Limits n L R) (z : Safe a H b L f) (stage : b < L) (m : Represents a.index B)
    (I : Input n) {i : ℕ} (row : i < L) {p q : Edge n → Meter n A}
    {u v w x : Meter n A} (step : ∀ e, Twin (p e) (q e)) (again : Twin u v)
    (restart : Twin w x) :
    Twin (bankAttempt B a I.degree b i p u w) (attemptRow a I.degree b i q v x) := by
  have cr := z.live.rows.counts i
  dsimp only [bankAttempt,attemptRow,load,CPU.address]
  rw [(m i row).1]
  apply Twin.visit
  apply Twin.toss
  intro j col
  have nlt := col.trans_le cr
  have dv := exact_enc (smaller (within lim).1 (I.degree_small ((a.index i).slot j)).le)
  rw [(m i row).2.2.1 j nlt,dv,hi_eq lim row]
  apply Twin.visit
  apply Twin.toss
  intro k _
  apply Twin.visit
  refine branch (k < I.degree ((a.index i).slot j)) (fun _ => ?_) (fun _ => again)
  · apply Twin.visit
    apply Twin.item
    intro e
    simp only [mult_eq lim z stage,(multiplicity_spec ..).1,(multiplicity_spec ..).2]
    apply Twin.visit
    apply Twin.toss
    intro y _
    apply Twin.visit
    exact branch (y < 1) (fun _ => step e) (fun _ => restart)

end Spanning.Memory.Register
