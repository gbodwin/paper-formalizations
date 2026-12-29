import Unlayered.Tolls
namespace Unlayered
open Grid Base SimpleGraph
noncomputable section

/-- Normalize a strictly exposing direction to assign its vector weight one. -/
structure Functional (W : Finset Vec) (v : Vec) where
  A : ℤ
  B : ℤ
  support : Exposes W v A B

namespace Functional
variable {W : Finset Vec} {v : Vec} (F : Functional W v)
def form (u : Vec) : ℤ := F.A*u.1 + F.B*u.2
def score (u : Vec) : ℝ := (F.form u : ℝ) / (F.form v : ℝ)
def value {w h : ℕ} (s : Cell w h) := F.score (x s,y s)

theorem pos : 0 < (F.form v : ℝ) := by
  have h : 0 < F.form v := F.support.1
  exact_mod_cast h

theorem one : F.score v = 1 := div_self F.pos.ne'

theorem strict {u : Vec} (hu : u ∈ W) :
    -1 < F.score u ∧ F.score u ≤ 1 ∧ (F.score u = 1 → u = v) := by
  obtain ⟨h₁,h₂,h₃⟩ := F.support.2 u hu
  unfold score
  rw [lt_div_iff₀ F.pos,div_le_iff₀ F.pos,div_eq_iff F.pos.ne',one_mul,neg_one_mul]
  unfold form
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,fun he => h₃ (by exact_mod_cast he)⟩

variable {w h r : ℕ}
theorem difference (s t : Cell w h) :
    F.value t - F.value s = F.score (x t - x s,y t - y s) := by
  unfold value score form
  push_cast
  ring

theorem step {s t : Cell w h} (e : (graph w h r W).Adj s t) :
    F.value t ≤ F.value s + 1 := by
  rcases Grid.generated e with h|h
  · have := (F.strict h).2.1
    rw [← F.difference] at this
    linarith
  · have := (F.strict h).1
    rw [← F.difference] at this
    linarith

theorem travel {s t : Cell w h} {u : Vec} {k : ℕ} (h : OnRay s u k t) :
    F.value t - F.value s = (k : ℝ)*F.score u := by
  rw [F.difference,h.1,h.2,add_sub_cancel_left,add_sub_cancel_left]
  unfold score form
  push_cast
  ring

theorem advance (hg : Conditions w h r W) (b : Index w h r W) {i : ℕ}
    (hi : i < len hg b) :
    F.value (point hg b (i+1)) - F.value (point hg b i) = F.score b.2.val := by
  have h₁ := F.travel (coords hg b hi.le)
  have h₂ := F.travel (coords hg b (show i+1 ≤ len hg b from hi))
  rw [Nat.cast_add,Nat.cast_one] at h₂
  linarith only [h₁,h₂]

end Functional

namespace Product.Config
variable (C : Config) (a : C.Demand)
abbrev OuterForm := Functional C.outer a.2.val
abbrev InnerForm := Functional C.inner (C.label a).2.val

def gain (F : C.OuterForm a) (b : C.Demand) := C.fee a * F.score b.2.val
def charge (G : C.InnerForm a) (b : C.Demand) :=
  (len C.hi (C.label b) : ℝ) * G.score (C.label b).2.val

/-- A finite comparison between pairs of directions suffices. The second
forward alternative is equality of the canonical inner displacement costs. -/
structure Separation (gap : ℕ) where
  outer : C.OuterForm a
  inner : C.InnerForm a
  enough : (gap : ℝ) ≤ C.fee a
  upper : ∀ b, C.gain a outer b + gap ≤ C.charge a inner b + (C.m+1) ∨
    (len C.hi (C.label a) : ℝ) ≤ C.charge a inner b
  lower : ∀ b, C.charge a inner b + gap ≤ C.gain a outer b + (C.m+1)

namespace Separation
variable {C a} {gap : ℕ} (S : C.Separation a gap)
def D (o : C.O) := C.fee a * (S.outer.value o - S.outer.value (C.loc a 0))
def φ (s : C.I) := S.inner.value s - S.inner.value (C.input a)

theorem total : S.D (C.loc a (len C.ho a)) = len C.ho a * C.fee a := by
  have h := S.outer.travel (spec C.ho a).choose_spec.1
  rw [S.outer.one,mul_one] at h
  unfold D loc
  rw [first_point,last_point,h,mul_comm]

theorem delta (b : C.Demand) (i : ℕ) (hi : i < len C.ho b) :
    S.D (C.loc b (i+1)) - S.D (C.loc b i) = C.gain a S.outer b := by
  have h := S.outer.advance C.ho b hi
  unfold D gain loc
  rw [← h]
  ring

theorem deltaInner (b : C.Demand) :
    S.φ (C.output b) - S.φ (C.input b) = C.charge a S.inner b := by
  have h := S.inner.travel (spec C.hi (C.label b)).choose_spec.1
  unfold φ output input charge
  linarith only [h]

def prices : C.Prices a gap where
  D := S.D
  φ := S.φ
  enough := S.enough
  start := by simp [D]
  finish := S.total
  zero := by simp [φ]
  step := by
    intro s t e
    unfold φ
    have h := S.inner.step (r := C.ri) e
    linarith
  forward := by
    intro b i hi
    have hd := S.delta b i hi
    have hp := S.deltaInner b
    rcases S.upper b with h|h
    · left; linarith
    right
    obtain ⟨_,hle,heq⟩ := S.outer.strict b.2.property
    have hf : 0 < C.fee a := by unfold fee; positivity
    unfold gain at hd
    refine ⟨by linarith [mul_le_mul_of_nonneg_left hle hf.le],?_,?_⟩
    · intro ha
      apply Subtype.ext
      apply heq
      apply mul_left_cancel₀ hf.ne'
      linarith only [hd,ha]
    · unfold fee
      linarith only [h,hp]
  backward := by
    intro b i hi
    linarith only [S.lower b,S.delta b i hi,S.deltaInner b]

end Separation
end Product.Config
end
end Unlayered
