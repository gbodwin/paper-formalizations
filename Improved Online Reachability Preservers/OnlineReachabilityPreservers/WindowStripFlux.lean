import OnlineReachabilityPreservers.WindowStripToll

/-! A comparison can stay on one main row or use two incidences of
a single auxiliary row. Integrate its net crossing weight in either case. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip.Cut
open Finset
variable {n limit d k : ℕ} {V I : Type*} {c : Cut n limit d}

/-- A representative of x and of y can be changed inside the
corresponding vertex orbits at a cost of at most two shifts each. -/
def Cross (c : Cut n limit d) (loc : V → ℕ) (rep : V → Label n limit d)
    (x y : V) (fee : ℤ) :=
  c.field.Pay 6 (rep x) (rep y)
    (c.side (loc y) (rep y) - c.side (loc x) (rep x) - fee)

variable {loc : V → ℕ} {rep : V → Label n limit d} {x y : V}
    {a b : Label n limit d} {f : ℤ}

theorem straight (l : c.Paid (loc x) (rep x) a 2) (r : c.Paid (loc y) (rep y) a 2)
    (eq : f = c.side (loc y) a - c.side (loc x) a) : c.Cross loc rep x y f := by
  unfold Paid at l r
  have h := (l.trans r.reverse).weaken (show 2+2 ≤ 6 by decide)
  unfold Cross
  exact (show c.side (loc x) a - c.side (loc x) (rep x) +
    -(c.side (loc y) a - c.side (loc y) (rep y)) =
    c.side (loc y) (rep y) - c.side (loc x) (rep x) - f by omega) ▸ h

theorem across (l : c.Paid (loc x) (rep x) a 2) (r : c.Paid (loc y) (rep y) b 2)
    (arm : c.Paid k a b 2)
    (eq : f = c.side k a - c.side (loc x) a + (c.side (loc y) b - c.side k b)) :
    c.Cross loc rep x y f := by
  unfold Paid at l r arm
  have h := (l.trans arm).trans r.reverse
  unfold Cross
  rw [show c.side (loc y) (rep y) - c.side (loc x) (rep x) - f =
    c.side (loc x) a - c.side (loc x) (rep x) + (c.side k b - c.side k a) +
    -(c.side (loc y) b - c.side (loc y) (rep y)) by omega]
  exact h

private theorem telescope {m : ℕ} (g : Fin (m+1) → ℤ) :
    (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last _) - g 0 := by
  rw [sum_sub_distrib]
  have a := Fin.sum_univ_castSucc g
  have b := Fin.sum_univ_succ g
  omega

theorem conserve [Nontrivial (ZMod d)] {rel : I → V → V → Prop}
    (b : Bridge rel k) (fee : I → V → V → ℤ)
    (step : ∀ i x y, rel i x y → c.Cross loc rep x y (fee i x y))
    (short : (k+2)*6 ≤ limit) :
    (∑ i, fee (b.arc i) (b.vertex i.castSucc) (b.vertex i.succ)) =
      fee b.river (b.vertex 0) (b.vertex (Fin.last _)) := by
  let val (v : V) := c.side (loc v) (rep v)
  have sum := Field.bridge (p := c.field) b rep
    (fun i x y => val y - val x - fee i x y) step short
  rw [sum_sub_distrib] at sum
  have eq := telescope (val ∘ b.vertex)
  simp only [Function.comp_apply] at eq
  omega

end OnlineReachabilityPreservers.WindowStrip.Cut
