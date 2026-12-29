import PathDiscrepancy.Ranks

/-! The actual graph at the vertical cuts. Use a predicate on sites to
choose which cuts are retained on each edge. True gives all subdivisions. -/
namespace PathDiscrepancy.Grid
open Finset Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R}

def grade (ψ : ℕ → R) (e : Edge) := (e.2 : R) + (ψ (e.1.1+1) - ψ e.1.1)

def mark (ψ : ℕ → R) (e : Edge) (x : C) : Site C :=
  (x,e.1.2 + ψ e.1.1 + (x.val - e.1.1) * grade ψ e)

def inside (e : Edge) (x y : C) :=
  (e.1.1 : R) ≤ x.val ∧ x.val < y.val ∧ y.val ≤ e.1.1 + (1:R)

def nextCut (B : Site C → Prop) (ψ : ℕ → R) (e : Edge) (x y : C) :=
  B (mark ψ e x) ∧ B (mark ψ e y) ∧
    ∀ z : C, x.val < z.val → z.val < y.val → ¬ B (mark ψ e z)

def segment (E : Finset Edge) (ψ : ℕ → R) (B : Site C → Prop) (p q : Site C) :=
  ∃ e ∈ E, inside e p.1 q.1 ∧ p = mark ψ e p.1 ∧ q = mark ψ e q.1 ∧ nextCut B ψ e p.1 q.1

def network (E : Finset Edge) (ψ : ℕ → R) (B : Site C → Prop) (p q : Site C) :=
  segment E ψ B p q ∨ segment E ψ B q p

abbrev expanded (E : Finset Edge) (ψ : ℕ → R) (p q : Site C) :=
  network E ψ (fun _ => True) p q

def rise (x y : Site C) := (y.2 - x.2) / (y.1.val - x.1.val)
def energy (x y : Site C) := |y.1.val - x.1.val| * (rise x y)^2

variable {E : Finset Edge} {ψ : ℕ → R} {e : Edge} {x y : C} {p q : Site C}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mark_point (ψ : ℕ → R) (e : Edge) (x : C) :
    point ψ e (x.val - e.1.1) = (x.val,(mark ψ e x).2) := by
  apply Prod.ext
  · change (e.1.1:R) + (x.val - e.1.1) = x.val
    ring
  · rfl

omit [IsStrictOrderedRing R] in
theorem rise_mark (ψ : ℕ → R) (e : Edge) (lt : x.val < y.val) :
    rise (mark ψ e x) (mark ψ e y) = grade ψ e := by
  apply (div_eq_iff (sub_ne_zero.mpr lt.ne')).mpr
  simp only [mark]
  ring

omit [IsStrictOrderedRing R] in
theorem energy_symm (x y : Site C) : energy x y = energy y x := by
  have eq : rise x y = rise y x := by
    unfold rise
    rw [← neg_sub y.2 x.2,← neg_sub y.1.val x.1.val,neg_div_neg_eq]
  rw [energy,energy,eq,abs_sub_comm]

theorem energy_nn (x y : Site C) : 0 ≤ energy x y :=
  mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem energy_mark (ψ : ℕ → R) (e : Edge) (lt : x.val < y.val) :
    energy (mark ψ e x) (mark ψ e y) = (y.val - x.val) * (grade ψ e)^2 := by
  rw [energy,rise_mark _ _ lt]
  exact congrArg (· * (grade ψ e)^2) (abs_of_pos (sub_pos.mpr lt))

omit [IsStrictOrderedRing R] in
theorem next_level (h : segment E ψ (fun _ => True) p q) :
    level q = level p + 1 := by
  obtain ⟨i,_,span,_,_,_,_,gap⟩ := h
  exact rank_next p.1.property span.2.1 (fun z hz l r => gap ⟨z,hz⟩ l r trivial)

omit [IsStrictOrderedRing R] in
theorem forward_expanded (h : expanded E ψ p q) (lt : level q = level p + 1) :
    segment E ψ (fun _ => True) p q := by
  rcases h with f|b
  · exact f
  · have := next_level b
    omega

noncomputable def strips (C : Finset R) (ψ : ℕ → R) (E : Finset Edge) :
    Strips (expanded E ψ) (@level R _ C) energy where
  height := Prod.snd
  width := width C
  slope := rise
  layers := by
    intro x y a
    rcases a with h|h
    · exact .inl (next_level h)
    · exact .inr (next_level h)
  nn := fun x y _ => energy_nn x y
  unique := fun _ _ h k => Prod.ext (level_inj h) k
  pos := by
    intro u v _ h
    rw [width_eq h]
    exact sub_pos.mpr (level_lt (by omega : level u < level v))
  step := by
    intro u v _ h
    rw [width_eq h]
    exact (mul_div_cancel₀ _ (sub_ne_zero.mpr
      (level_lt (by omega : level u < level v)).ne')).symm
  energy := by
    intro u v _ h
    rw [width_eq h,energy,abs_of_pos (sub_pos.mpr (level_lt (by omega : level u < level v)))]

end PathDiscrepancy.Grid
