import Spanning.FiniteBankChange

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ}

/-- Diagnostic counters never control a branch or an array access. -/
def operations (a : Live (Vertex n)) (b : ℕ) : Option (Edge n) → ℕ
| none => 2*n
| some e =>
  let l := isHere a b e.1
  let u := isHere a b e.2
  let i := a.names (if l then e.1 else e.2)
  2*a.table.count i + 2*amount a l e.1 + amount a u e.2 + (height n + 1)

theorem operations_eq (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n) (b : ℕ)
    (e : Option (Edge n)) : operations a b e = (commit a d o b e).2 := by
  cases e <;> rfl

def banksDriver (deg : Vertex n → ℕ) (o : Order n) (L R : ℕ) :
    ℕ → ℕ → Cells n L → RAM.Heap → ℕ → ℕ → ℕ → Meter n (Result n)
| 0, _, s, H, d, u, _ => .visit 4 (Meter.endRun H (view o.base s) d u)
| fuel+1, b, s, H, d, u, t =>
  let a := view o.base s
  .visit 5 (if b < L then
    let h := look s.rows 0
    .visit (h.steps+10) (if 0 < h.val.mass then
      sweepB s.rows a deg b (fun e q =>
        let z := changeCells s deg o b H e
        .visit (z.steps+8) (banksDriver deg o L R fuel (if e.isSome then b else incr L b)
          z.val.1 z.val.2 (d+(count L R b).val) (u+operations a b e) q))
        (count L R b).val none t
    else
      let z := refillCells L a deg o (incr L b)
      .visit (resetCost L a deg o (incr L b)+5) (banksDriver deg o L R fuel (incr L b)
        z H d (u+2*n) t))
  else .visit 4 (Meter.endRun H a d u))

theorem banks_driver (I : Input n) (h : Limits n L R) (o : Order n)
    (fuel b : ℕ) (s : Cells n L) (H : RAM.Heap) (d u t : ℕ)
    (a : Live (Vertex n)) (eq : view o.base s = a) (z : Safe a H b L fuel) :
    Twin (banksDriver I.degree o L R fuel b s H d u t)
      (CPU.execute I.degree o L R (L*99) fuel b a H d u t) := by
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  induction fuel generalizing b s a H d u t with
  | zero => rw [banksDriver,CPU.execute,eq]; exact .visit _ (.halt _)
  | succ fuel ih =>
    subst a
    have m : Represents (view o.base s).index s.rows := decode_rep _ _
    rw [banksDriver,CPU.execute]
    apply Twin.visit
    have tag : Tags L (view o.base s) := fun x => ((fields z (space h)).2.2.2 x).2
    by_cases yes : b < L
    · simp only [ite_eq_left yes,look_eq (space h) m z.live.rows,count_eq h yes,incr_eq (space h) yes]
      apply Twin.visit
      by_cases mass : 0 < (header (view o.base s).index 0 L).val.mass
      · simp only [ite_eq_left mass]
        refine same_sweepB h z yes m I ?_ _ none (by trivial) _
        intro e q r
        obtain ⟨v,c⟩ := change_view h o s z I yes r
        rw [c,operations_eq (view o.base s) I.degree o]
        apply Twin.visit
        rw [(maintain_spec (view o.base s) I.degree o b H e small h.nLarge).1]
        rw [(maintain_spec (view o.base s) I.degree o b H e small h.nLarge).1] at v
        obtain ⟨ok,link⟩ := update_cells z.live h.nLarge I o yes r
        obtain ⟨v1,v2⟩ := Prod.mk.inj v
        rw [v2]
        apply ih
        · exact v1
        exact next_cells z ok (tree_cells z.heap e)
          (by split <;> omega) link (RAM.update_cost H e)
      · simp only [ite_eq_right mass,reset_cost,resetSlots_eq h tag I o yes]
        apply Twin.visit
        rw [(rebuild_spec (view o.base s) I.degree o (b+1) small h.nLarge).1]
        apply ih
        · rw [refill_view h tag I o yes,resetSlots_eq h tag I o yes]
          exact (rebuild_spec _ _ _ _ small h.nLarge).1
        · exact next_cells z (refill_cells z.live h.nLarge I _ o) z.heap yes
            (Nat.le_add_right ..) (Nat.le_add_right ..)
    · simp only [ite_eq_right yes]
      exact .visit _ (.halt _)

end Spanning.Memory.Register
