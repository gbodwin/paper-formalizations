import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Bodwin–Zhang, arXiv 2209.03950v3. Ratings and probabilities use real arithmetic. -/
noncomputable section
open Set
namespace OpponentIndifference

structure System where
  σ : ℝ → ℝ → ℝ
  α : ℝ → ℝ → ℝ
  prob : ∀ x y, σ x y ∈ Icc 0 1
  cont : Continuous (fun p : ℝ × ℝ => σ p.1 p.2)
  mono : ∀ y, Monotone (fun x => σ x y)
  anti : ∀ x, Antitone (σ x)
  draw : ∀ x y, σ x y + σ y x = 1
  nonneg : ∀ x y, 0 ≤ α x y
  pos : ∀ x y, 0 < α x y + α y x
  fair : ∀ x y, α x y * σ x y - α y x * σ y x = 0

namespace System
variable (R : System)

def K (x y : ℝ) := R.α x y + R.α y x
def gain (x u y v : ℝ) := R.α x y * R.σ u v - R.α y x * R.σ v u
def d (x y : ℝ) := R.σ x y - 1/2

def Trivial (S : Set ℝ := univ) := ∀ x ∈ S, ∀ y ∈ S, R.d x y = 0

def OI (S : Set ℝ := univ) := ∃ g : ℝ → ℝ → ℝ,
  ∀ x ∈ S, ∀ u ∈ S, ∀ y ∈ S, R.gain x u y y = g x u

def Strong (S : Set ℝ := univ) := ∃ g : ℝ → ℝ → ℝ → ℝ,
  ∀ x ∈ S, ∀ u ∈ S, ∀ y ∈ S, ∀ δ, y + δ ∈ S → R.gain x u y (y + δ) = g x u δ

def FullScale := ∃ p : ℝ, 1/2 < p ∧ ∃ r : ℕ → ℝ, StrictMono r ∧
  ∀ n, p ≤ R.σ (r (n+1)) (r n)

def KConst (S : Set ℝ) := ∃ k, ∀ x ∈ S, ∀ y ∈ S, R.K x y = k
def Bis (S : Set ℝ) (f : ℝ → ℝ) := ∀ x ∈ S, ∀ y ∈ S, R.d x y = f x - f y
def Sep (S : Set ℝ) := ∃ (f : ℝ → ℝ) (c : ℝ), MapsTo f S (Icc c (c+1/2)) ∧ R.Bis S f

def TI (S : Set ℝ) := ∃ f : ℝ → ℝ, (∀ t, f t ∈ Icc 0 1) ∧
  ∀ x ∈ S, ∀ y ∈ S, R.σ x y = f (x-y)

def Close (P x y : ℝ) := -P < R.d x y ∧ R.d x y < P
def POI (P : ℝ) := ∃ g : ℝ → ℝ → ℝ, ∀ x u y,
  R.Close P x y → R.Close P u y → R.gain x u y y = g x u
def PS (P : ℝ) := ∃ g : ℝ → ℝ → ℝ → ℝ, ∀ x u y δ,
  R.Close P x y → R.Close P u (y+δ) → R.gain x u y (y+δ) = g x u δ
def LocalOI (P : ℝ) := ∀ a b, a < b → -P < R.d a b → R.OI (Ioo a b)
def LocalS (P : ℝ) := ∀ a b, a < b → -P < R.d a b → R.Strong (Ioo a b)
def PBis (P : ℝ) (f : ℝ → ℝ) := ∀ x y, R.Close P x y → R.d x y = f x - f y
def PSep (P : ℝ) := ∃ f, Monotone f ∧ R.PBis P f
def PK (P : ℝ) := ∃ k, ∀ x y, R.Close P x y → R.K x y = k
def PTI (P : ℝ) := ∃ f : ℝ → ℝ, (∀ t, f t ∈ Icc 0 1) ∧
  ∀ x y, R.Close P x y → R.σ x y = f (x-y)
def Sonas (m s : ℝ) := 0 < m ∧ 0 < s ∧ ∀ x y, |x-y| ≤ s → R.d x y = m*x - m*y

theorem sym (x y : ℝ) : R.d x y = - R.d y x := by unfold d; linarith [R.draw x y]
@[simp] theorem diag (x : ℝ) : R.d x x = 0 := by linarith [R.sym x x]
theorem bound (x y : ℝ) : R.d x y ≤ 1/2 := by unfold d; linarith [(R.prob x y).2]
theorem inc (y : ℝ) : Monotone (fun x => R.d x y) :=
  fun _ _ h => sub_le_sub (R.mono y h) le_rfl
theorem dec (x : ℝ) : Antitone (R.d x) :=
  fun _ _ h => sub_le_sub (R.anti x h) le_rfl
theorem dc : Continuous (fun p : ℝ × ℝ => R.d p.1 p.2) := R.cont.sub continuous_const
theorem kc (x y : ℝ) : R.K x y = R.K y x := add_comm _ _
theorem kp (x y : ℝ) : 0 < R.K x y := R.pos x y

theorem adjust (x y : ℝ) : R.α x y = R.K x y * R.σ y x := by
  unfold K
  linear_combination R.fair x y - R.α x y * R.draw x y

theorem lemma1 (x u y v : ℝ) :
    R.gain x u y v = R.K x y * (R.d u v - R.d x y) := by
  unfold gain K d
  linear_combination R.fair x y - R.α y x * R.draw u v + R.α y x * R.draw x y

variable {R} {S : Set ℝ} {x y z u : ℝ}
theorem Strong.oi (h : R.Strong S) : R.OI S := by
  obtain ⟨g,hg⟩ := h
  exact ⟨fun a b => g a b 0, fun a ha b hb c hc => by
    simpa using hg a ha b hb c hc 0 (by simpa)⟩

theorem OI.eq (h : R.OI S) (hx : x ∈ S) (hu : u ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    R.K x y * (R.d u y - R.d x y) = R.K x z * (R.d u z - R.d x z) := by
  obtain ⟨g,hg⟩ := h
  rw [← R.lemma1, ← R.lemma1, hg x hx u hu y hy, hg x hx u hu z hz]

theorem OI.lemma2 (h : R.OI S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (a : R.d x z = 0) (b : R.d y z = 0) : R.d x y = 0 := by
  have e := h.eq hy hx hy hz
  simpa [(R.kp y y).ne', a,b] using e

theorem OI.lemma3 (h : R.OI S) (nt : ¬ R.Trivial S) (hx : x ∈ S) :
    ∃ y ∈ S, R.d x y ≠ 0 := by
  by_contra! hn
  exact nt fun a ha b hb => h.lemma2 ha hb hx (by rw [R.sym,hn a ha,neg_zero])
    (by rw [R.sym,hn b hb,neg_zero])

theorem OI.lemma4 (h : R.OI S) (hx : x ∈ S) (hy : y ∈ S) (a : R.d x y ≠ 0) :
    R.K x x = R.K x y := by
  have e := h.eq hx hy hx hy
  rw [R.diag,R.diag,R.sym y x,sub_zero,zero_sub] at e
  exact mul_right_cancel₀ (neg_ne_zero.mpr a) e

theorem OI.row (h : R.OI S) (nt : ¬ R.Trivial S) (hx : x ∈ S) (hy : y ∈ S) :
    R.K x x = R.K x y := by
  by_cases t : R.d x y = 0
  · obtain ⟨z,hz,hz'⟩ := h.lemma3 nt hx
    have nz : R.d z x ≠ 0 := by rw [R.sym]; exact neg_ne_zero.mpr hz'
    have ny : R.d z y ≠ 0 := fun b => hz' (h.lemma2 hx hz hy t b)
    have e := h.eq hz hx hx hy
    rw [← h.lemma4 hz hx nz, ← h.lemma4 hz hy ny, R.diag,t] at e
    have f : R.d z x = R.d z y := by linarith [mul_left_cancel₀ (R.kp z z).ne' e]
    have g := h.eq hx hz hx hy
    rw [R.diag, t, f, sub_zero] at g
    exact mul_right_cancel₀ ny g
  · exact h.lemma4 hx hy t

theorem OI.lemma5 (h : R.OI S) (nt : ¬ R.Trivial S) : R.KConst S := by
  obtain ⟨a,ha⟩ : S.Nonempty := by
    by_contra e
    exact nt fun x hx => (e ⟨x,hx⟩).elim
  refine ⟨R.K a a, fun x hx y hy => ?_⟩
  rw [← h.row nt hx hy, h.row nt hx ha, R.kc, ← h.row nt ha hx]

theorem OI.lemma6 (h : R.OI S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    R.d x y = R.d x z - R.d y z := by
  by_cases t : R.Trivial S
  · rw [t x hx y hy,t x hx z hz,t y hy z hz,sub_zero]
  have e := h.eq hy hx hy hz
  rw [← h.row t hy hz, R.diag, sub_zero] at e
  exact mul_left_cancel₀ (R.kp y y).ne' e
end System
end OpponentIndifference
