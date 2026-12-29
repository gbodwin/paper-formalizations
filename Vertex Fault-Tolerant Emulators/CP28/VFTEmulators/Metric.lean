import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2

namespace VFTEmulators
open scoped ENNReal
noncomputable section

abbrev Graph (V : Type*) := Finset (Sym2 V)
abbrev Weight (V : Type*) := V → V → ℝ≥0∞

variable {V : Type*} {G H J : Graph V} {F : Finset V} {x y z : V}
  {w : Weight V} {a b : ℝ≥0∞}

/-- Diagonal entries have no effect on walks. All output links will be off diagonal. -/
def Adj (G : Graph V) (x y : V) : Prop := x ≠ y ∧ s(x,y) ∈ G

theorem Adj.rev (h : Adj G x y) : Adj G y x :=
  ⟨Ne.symm h.1, Sym2.eq_swap ▸ h.2⟩

theorem Adj.mono (h : Adj G x y) (hG : G ⊆ H) : Adj H x y := ⟨h.1, hG h.2⟩

/-- Finite walks with exact total cost. Even the length zero walk must survive. -/
inductive Route (G : Graph V) (w : Weight V) (F : Finset V) : V → V → ℝ≥0∞ → Prop
| nil {x : V} : x ∉ F → Route G w F x x 0
| cons {x y z : V} {a : ℝ≥0∞} : x ∉ F → Adj G x y → Route G w F y z a →
    Route G w F x z (w x y + a)

theorem Route.start (p : Route G w F x y a) : x ∉ F := by cases p <;> assumption
theorem Route.stop (p : Route G w F x y a) : y ∉ F := by
  induction p with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

theorem Route.join (p : Route G w F x y a) (q : Route G w F y z b) :
    Route G w F x z (a+b) := by
  induction p with
  | nil _ => simpa using q
  | cons hx he _ ih => rw [add_assoc]; exact .cons hx he (ih q)

theorem Route.mono (p : Route G w F x y a) (h : G ⊆ H) : Route H w F x y a := by
  induction p with
  | nil hx => exact .nil hx
  | cons hx he _ ih => exact .cons hx (he.mono h) ih

def dist (G : Graph V) (w : Weight V) (F : Finset V) (x y : V) : ℝ≥0∞ :=
  ⨅ a : {a // Route G w F x y a}, a.val

theorem dist_le (p : Route G w F x y a) : dist G w F x y ≤ a :=
  iInf_le (fun t : {t // Route G w F x y t} => t.val) ⟨a,p⟩

theorem le_dist (h : ∀ c, Route G w F x y c → a ≤ c) : a ≤ dist G w F x y :=
  le_iInf fun c => h c.val c.property

theorem self (G : Graph V) (w : Weight V) (hx : x ∉ F) : dist G w F x x = 0 :=
  le_antisymm (dist_le (.nil hx)) zero_le

theorem edge (w : Weight V) (hx : x ∉ F) (hy : y ∉ F) (h : Adj G x y) :
    dist G w F x y ≤ w x y := by
  simpa using dist_le (Route.cons (w := w) hx h (.nil hy))

theorem tri (G : Graph V) (w : Weight V) (F : Finset V) (x y z : V) :
    dist G w F x z ≤ dist G w F x y + dist G w F y z := by
  unfold dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun q => dist_le (p.property.join q.property)

theorem antitone (h : H ⊆ J) (w : Weight V) (F : Finset V) (x y : V) :
    dist J w F x y ≤ dist H w F x y :=
  le_dist fun _ p => dist_le (p.mono h)

abbrev cost (G H : Graph V) (w : Weight V) (F : Finset V) :=
  dist H (dist G w F) F

theorem no_contraction (G H : Graph V) (w : Weight V) (F : Finset V) (x y : V) :
    dist G w F x y ≤ cost G H w F x y := by
  apply le_dist
  intro c p
  induction p with
  | nil hx => exact (self G w hx).le
  | @cons x y z _ _ _ _ ih =>
    exact (tri G w F x y z).trans (add_le_add le_rfl ih)

def UnderFaults (f : ℕ) (P : Finset V → V → V → Prop) : Prop :=
  ∀ F : Finset V, F.card ≤ f → ∀ x y, x ∉ F → y ∉ F → P F x y

def Spanner (G H : Graph V) (w : Weight V) (f t : ℕ) : Prop :=
  H ⊆ G ∧ UnderFaults f fun F u v => dist H w F u v ≤ t * dist G w F u v

def Emulator (G H : Graph V) (w : Weight V) (f t : ℕ) : Prop :=
  UnderFaults f fun F u v => dist G w F u v ≤ cost G H w F u v ∧
    cost G H w F u v ≤ t * dist G w F u v

def unitW : Weight V := fun _ _ => 1

def Additive (G H : Graph V) (f r : ℕ) : Prop :=
  UnderFaults f fun F u v => dist G unitW F u v ≤ cost G H unitW F u v ∧
    cost G H unitW F u v ≤ dist G unitW F u v + r

theorem of_edges {f t : ℕ} (ht : 0 < t)
    (h : UnderFaults f fun F x y => Adj G x y → cost G H w F x y ≤ t * w x y) :
    Emulator G H w f t := by
  intro F hF u v _ _
  refine ⟨no_contraction .., ?_⟩
  unfold dist
  rw [ENNReal.mul_iInf_of_ne (by simpa using ht.ne') (by simp)]
  apply le_iInf
  intro c
  have hd := c.property
  change cost G H w F u v ≤ t * c.val
  generalize c.val = d at hd ⊢
  clear c
  induction hd with
  | nil hx => simp [cost, self _ _ hx]
  | @cons x y z _ hx he p ih =>
    rw [mul_add]
    exact (tri H (dist G w F) F x y z).trans (add_le_add (h F hF x y hx p.start he) (ih p.start p.stop))

end
end VFTEmulators
