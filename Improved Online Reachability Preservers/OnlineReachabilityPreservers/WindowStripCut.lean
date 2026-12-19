import OnlineReachabilityPreservers.WindowStripIntegration

/-! Integrate the weight of a single boundary. The weight is constant
on each orbit of the level at the boundary. A label change at a node
uses only the levels touching that node. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
variable {n limit d : ℕ}

/-- Node k touches levels k-1 and k, allowing one-sided boundary nodes. -/
def Touch (k : ℕ) (i : Fin n) := i.val ≤ k ∧ k ≤ i.val+1

structure Cut (n limit d : ℕ) where
  index : Fin n
  weight : Label n limit d → ℤ
  fixed : ∀ a x, weight (shift limit index a * x) = weight x

namespace Cut
variable (c : Cut n limit d)

def side (k : ℕ) (x : Label n limit d) := if c.index.val < k then c.weight x else 0

theorem same (k : ℕ) (i : Fin n) (near : Touch k i) : Varies (c.side i.val) (c.side k) i := by
  intro a x
  by_cases eq : i = c.index
  · subst i
    simp [side,c.fixed]
  have ne : i.val ≠ c.index.val := fun e => eq (Fin.ext e)
  unfold Touch at near
  have e : c.index.val < k ↔ c.index.val < i.val := by omega
  simp only [side,e]

def field : Field n limit d where
  val i := c.side i.val
  compatible i j e := by
    unfold Apart at e
    exact ⟨c.side (max i.val j.val),c.same _ _ (by unfold Touch;omega),
      c.same _ _ (by unfold Touch;omega)⟩

def Paid (k : ℕ) (x y : Label n limit d) (m : ℕ) :=
  c.field.Pay m x y (c.side k y - c.side k x)

variable {c} {k m q : ℕ} {x y z : Label n limit d}

theorem paid (c : Cut n limit d) {i : Fin n} (near : Touch k i) (a : ZMod d)
    (x : Label n limit d) : c.Paid k x (shift limit i a * x) 1 :=
  Field.Pay.step (p := c.field) (c.same _ _ near) a x

theorem Paid.trans (h : c.Paid k x y m) (e : c.Paid k y z q) : c.Paid k x z (m+q) := by
  unfold Paid at *
  simpa only [show c.side k y - c.side k x + (c.side k z - c.side k y) =
      c.side k z - c.side k x by omega] using h.trans e

end Cut
end OnlineReachabilityPreservers.WindowStrip
