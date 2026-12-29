import Mathlib.Basic.ENNReal.Inv
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Undirected weighted walks and Definitions 1–4 of arXiv:2209.03675v2. -/
noncomputable section
open scoped ENNReal
namespace EpicFail
variable {V : Type*}
abbrev Edges (V : Type*) := Finset (Sym2 V)
abbrev Weight (V : Type*) := Sym2 V → ℝ≥0∞

/-- A finite walk of a specified cost. The edge set, unlike its cost, is discrete. -/
inductive Route (E : Edges V) (w : Weight V) : V → V → ℝ≥0∞ → Prop
  | nil (x : V) : Route E w x x 0
  | step {x y z c} : s(x,y) ∈ E → Route E w y z c → Route E w x z (w s(x,y) + c)

variable {E H : Edges V} {w a : Weight V} {x y z : V} {b c : ℝ≥0∞}

theorem Route.single (h : s(x,y) ∈ E) : Route E w x y (w s(x,y)) := by
  simpa using Route.step h (Route.nil (w := w) y)

theorem Route.append (p : Route E w x y b) (q : Route E w y z c) :
    Route E w x z (b + c) := by
  induction p with
  | nil => simpa using q
  | step h _ ih => rw [add_assoc]; exact .step h (ih q)

theorem Route.flip (p : Route E w x y b) : Route E w y x b := by
  induction p with
  | nil => exact .nil _
  | step h _ ih =>
    rw [add_comm, Sym2.eq_swap]
    exact ih.append (.single (Sym2.eq_swap ▸ h))

def dist (E : Edges V) (w : Weight V) (x y : V) : ℝ≥0∞ :=
  ⨅ c : {c // Route E w x y c}, c.val

theorem Route.bound (p : Route E w x y b) : dist E w x y ≤ b :=
  iInf_le (fun c : {c // Route E w x y c} => c.val) ⟨b,p⟩

theorem le_dist (h : ∀ c, Route E w x y c → b ≤ c) : b ≤ dist E w x y :=
  le_iInf fun c => h _ c.property

@[simp] theorem dist_self : dist E w x x = 0 :=
  le_antisymm (Route.nil x).bound bot_le

theorem dist_symm (E : Edges V) (w : Weight V) (x y : V) : dist E w x y = dist E w y x :=
  le_antisymm (le_dist fun _ p => p.flip.bound) (le_dist fun _ p => p.flip.bound)

theorem triangle (E : Edges V) (w : Weight V) (x y z : V) :
    dist E w x z ≤ dist E w x y + dist E w y z := by
  unfold dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun q => (p.property.append q.property).bound

theorem direct (h : s(x,y) ∈ E) : dist E w x y ≤ w s(x,y) :=
  (Route.single h).bound

/-- The all-pairs stretch argument, including the empty family of routes. -/
theorem stretch {t : ℕ} (ht : 0 < t)
    (h : ∀ u v, s(u,v) ∈ E → dist H a u v ≤ t * w s(u,v)) :
    dist H a x y ≤ t * dist E w x y := by
  have aux : ∀ {u v c}, Route E w u v c → dist H a u v ≤ t * c := by
    intro u v c p
    induction p with
    | nil => simp
    | @step u v z c he _ ih =>
      rw [mul_add]
      exact (triangle H a u v z).trans (add_le_add (h u v he) ih)
  unfold dist
  rw [ENNReal.mul_iInf_of_ne (by positivity) (ENNReal.natCast_ne_top _)]
  exact le_iInf fun p => aux p.property

theorem compare_cost (h : ∀ u v, s(u,v) ∈ E → dist H a u v ≤ w s(u,v)) :
    dist H a x y ≤ dist E w x y := by
  simpa using stretch (x := x) (y := y) (t := 1) Nat.one_pos
    (E := E) (H := H) (a := a) (w := w) (by simpa using h)

theorem more_edges (h : E ⊆ H) : dist H w x y ≤ dist E w x y :=
  compare_cost fun _ _ he => direct (h he)

def update (E : Edges V) (w : Weight V) : Weight V :=
  Sym2.lift ⟨dist E w, dist_symm E w⟩

@[simp] theorem update_pair : update E w s(x,y) = dist E w x y := rfl

theorem updated_ge (E H : Edges V) (w : Weight V) (x y : V) :
    dist E w x y ≤ dist H (update E w) x y :=
  compare_cost fun _ _ _ => le_rfl

theorem updated_eq (h : s(x,y) ∈ H) : dist H (update E w) x y = dist E w x y :=
  le_antisymm (direct h) (updated_ge E H w x y)

def Approximates (E H : Edges V) (w a : Weight V) (t : ℕ) : Prop :=
  ∀ u v, dist E w u v ≤ dist H a u v ∧ dist H a u v ≤ t * dist E w u v

def Spanner (E H : Edges V) (w : Weight V) (t : ℕ) : Prop :=
  H ⊆ E ∧ Approximates E H w w t

def Emulator (E H : Edges V) (w : Weight V) (t : ℕ) : Prop :=
  Approximates E H w (update E w) t

variable [DecidableEq V]
def EFTSpanner (E H : Edges V) (w : Weight V) (f t : ℕ) : Prop :=
  H ⊆ E ∧ ∀ F : Edges V, F ⊆ E → F.card ≤ f → Spanner (E \ F) (H \ F) w t

def EFT (E H : Edges V) (w : Weight V) (f t : ℕ) : Prop :=
  ∀ F : Edges V, F ⊆ E → F.card ≤ f → Emulator (E \ F) H w t

theorem EFTSpanner.toEFT {f t} (hs : EFTSpanner E H w f t) : EFT E H w f t := by
  intro F hF hc u v
  obtain ⟨sub,sp⟩ := hs.2 F hF hc
  refine ⟨updated_ge _ _ _ _ _, le_trans (compare_cost ?_) (sp u v).2⟩
  intro x y h
  rw [updated_eq (Finset.mem_sdiff.mp h).1]
  exact direct (sub h)

end EpicFail
