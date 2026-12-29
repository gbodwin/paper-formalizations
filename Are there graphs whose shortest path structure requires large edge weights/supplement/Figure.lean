import Certificates
import Mathlib.Data.Fin.VecNotation
noncomputable section
set_option autoImplicit false
namespace BBW.Fig
-- left, top, right, bottom. Zero matrix entries mark absent edges.
abbrev V := Fin 4
abbrev M := V → V → ℕ
def g : M := ![![0,97,500,53],![97,0,5,0],![500,5,0,83],![53,0,83,0]]
def h : M := ![![0,1,4,2],![1,0,1,0],![4,1,0,1],![2,0,1,0]]
def dg : M := ![![0,97,102,53],![97,0,5,88],![102,5,0,83],![53,88,83,0]]
def dh : M := ![![0,1,2,2],![1,0,1,2],![2,1,0,1],![2,2,1,0]]
def E (x y : V) := g x y > 0
instance (x y : V) : Decidable (E x y) := inferInstanceAs (Decidable (g x y > 0))
def wt (w : M) : Weight V := fun a b => w a b
def Valid (w d : M) :=
    (∀ a b, E a b → 0 < w a b) ∧ (∀ a b, w a b = w b a) ∧
    (∀ y, d y y = 0) ∧ (∀ y a b, E a b → d y a ≤ w a b + d y b) ∧
    ∀ y a, a ≠ y → ∃ b, E a b ∧ d y a = w a b + d y b
theorem validG : Valid g dg := by unfold Valid; decide
theorem validH : Valid h dh := by unfold Valid; decide
theorem same : ∀ y a b, E a b →
    (dg y a = g a b + dg y b ↔ dh y a = h a b + dh y b) := by decide
theorem pos {w d : M} (v : Valid w d) : Positive E (wt w) := by
  intro a b e; unfold wt; exact_mod_cast v.1 a b e
def lab {w d : M} (v : Valid w d) (y : V) : Cert.Label E (wt w) y (d y) where
  ok _ := True
  final := trivial
  zero := v.2.2.1 y
  back := fun _ _ _ _ => trivial
  bound := by
    intro a b e _; unfold wt; exact_mod_cast v.2.2.2.1 y a b e
  step := by
    intro a _ ne
    obtain ⟨b,e,t⟩ := v.2.2.2.2 y a ne
    exact ⟨b,e,trivial,by unfold wt; exact_mod_cast t⟩

theorem figure1 :
    (∀ x y, E x y ↔ E y x) ∧ (∀ x y, h x y = h y x ∧ g x y = g y x) ∧
    Preserves E (wt g) (wt h) ∧ Preserves E (wt h) (wt g) ∧
    Aspect E (wt g) 100 ∧ Aspect E (wt h) 4 := by
  refine ⟨by decide,by decide,?_,?_,?_,?_⟩
  · intro x y p s
    apply Cert.transfer (lab validH y) (lab validG y) (pos validH) _ p s
    intro a b e _ t
    simp only [wt,← Nat.cast_add,Nat.cast_inj] at *
    exact (same y a b e).mpr t
  · intro x y p s
    apply Cert.transfer (lab validG y) (lab validH y) (pos validG) _ p s
    intro a b e _ t
    simp only [wt,← Nat.cast_add,Nat.cast_inj] at *
    exact (same y a b e).mp t
  · refine ⟨pos validG,5,500,⟨⟨1,2,by decide,?_⟩,?_⟩,⟨⟨0,2,by decide,?_⟩,?_⟩,by norm_num⟩
    · change ((5:ℕ):ℝ) = 5; norm_num
    · intro a b e; unfold wt; exact_mod_cast (show ∀ a b, E a b → 5 ≤ g a b by decide) a b e
    · change ((500:ℕ):ℝ) = 500; norm_num
    · intro a b e; unfold wt; exact_mod_cast (show ∀ a b, E a b → g a b ≤ 500 by decide) a b e
  · refine ⟨pos validH,1,4,⟨⟨1,2,by decide,?_⟩,?_⟩,⟨⟨0,2,by decide,?_⟩,?_⟩,by norm_num⟩
    · change ((1:ℕ):ℝ) = 1; norm_num
    · intro a b e; unfold wt; exact_mod_cast (show ∀ a b, E a b → 1 ≤ h a b by decide) a b e
    · change ((4:ℕ):ℝ) = 4; norm_num
    · intro a b e; unfold wt; exact_mod_cast (show ∀ a b, E a b → h a b ≤ 4 by decide) a b e
end BBW.Fig
