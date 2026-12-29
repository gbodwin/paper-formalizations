import Spanning.FiniteGate

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {A : Type}

def attempt (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L i : ℕ)
    (next : Edge n → Meter n A) (again restart : Meter n A) : Meter n A :=
  let slots := bank L (fun j => (a.index j).count) (enc L i)
  .visit 3 (Meter.toss slots.val fun j =>
    let v := slot a L i j
    let top := enc L (d v)
    .visit 8 (Meter.toss (hi L i).val fun k =>
      .visit 2 (if k < top.val then
        .visit 2 (Meter.item v top.val fun e =>
          .visit 20 (Meter.toss (mult a b L e).val fun y =>
            .visit 2 (if y < 1 then next e else restart)))
        else again)))

theorem branch (P : Prop) [Decidable P] {p q u v : Meter n A}
    (yes : P → Twin p q) (no : ¬P → Twin u v) :
    Twin (if P then p else u) (if P then q else v) := by
  by_cases h : P
  · simp only [ite_eq_left h]; exact yes h
  · simp only [ite_eq_right h]; exact no h

theorem same_attempt (lim : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (I : Input n) {i : ℕ} (row : i < L) {p q : Edge n → Meter n A}
    {u v w x : Meter n A} (step : ∀ e, Twin (p e) (q e)) (again : Twin u v)
    (restart : Twin w x) :
    Twin (attempt a I.degree b L i p u w) (attemptRow a I.degree b i q v x) := by
  have idx : (enc L i).val = i := exact_enc (smaller (space lim).total (by omega))
  have cr := z.live.rows.counts i
  have slots := exact_enc (smaller (within lim).1 cr)
  dsimp only [attempt,bank,attemptRow,load,CPU.address]
  rw [idx,slots]
  apply Twin.visit
  apply Twin.toss
  intro j col
  have nlt := col.trans_le cr
  have dv := exact_enc (smaller (within lim).1 (I.degree_small ((a.index i).slot j)).le)
  rw [slot_eq lim row nlt,dv,hi_eq lim row]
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

theorem same_choose (s : Space n L) (r : Rows a.index n) {p q : ℕ → Meter n A}
    (step : ∀ i < L, Twin (p i) (q i)) :
    Twin (Register.choose a L p) (chooseRow a L q) := by
  rw [choose_eq s r]
  unfold chooseRow
  apply Twin.visit
  apply Twin.toss
  intro x hx
  rw [(header_spec _ _ _).1,scan_eq] at hx
  obtain ⟨i,t,u,_⟩ := scan_live (x := x) (w := weightsAt a.index) (L := L) hx
  apply Twin.visit
  rw [(header_spec _ _ _).1,u]
  exact step i t

end Spanning.Memory.Register
