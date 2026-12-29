import OptimalInner.Core

namespace OptimalInner.Core

def jump (p : Pt) (v : ℤ) : Pt := (p.1 + v, p.2 + v^2)

def Unit (p q : Pt) : Prop :=
  q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨
  q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)

def Step (m : ℤ) (p q : Pt) : Prop :=
  Unit p q ∨ ∃ v, Dir m v ∧ (q = jump p v ∨ p = jump q v)

def Walk (m : ℤ) (π : ℕ → Pt) (n : ℕ) : Prop :=
  ∀ i < n, Step m (π i) (π (i+1))

theorem next_point (w : ℤ) (b : Pt) (k j : ℤ) :
    point w b k (j+1) = jump (point w b k j) w := by
  unfold point jump
  dsimp
  congr 1 <;> ring

theorem core_walk {m w : ℤ} (hw : Dir m w) (b : Pt) (k : ℤ) (n : ℕ) :
    Walk m (fun i => point w b k i) n := by
  intro i _
  refine Or.inr ⟨w,hw,Or.inl ?_⟩
  simp only [Nat.cast_add, Nat.cast_one, next_point]

theorem jump_diff (p : Pt) (w v : ℤ) :
    score w (jump p v) = score w p + (2*w*v-v^2) := by
  unfold score jump
  dsimp
  ring

theorem best_step {m w : ℤ} {p q : Pt} (hm : 0 < m) (hw : Dir m w)
    (hs : Step m p q) :
    score w q < score w p + w^2 ∨ q = jump p w := by
  have hw' : 12 ≤ w := by linarith [hw.1]
  rcases hs with h | ⟨v,hv,h | h⟩
  · left
    rcases h with rfl | rfl | rfl | rfl <;> unfold score <;> dsimp <;>
      nlinarith [sq_nonneg (w-2)]
  · subst q
    by_cases e : v = w
    · right; rw [e]
    · left; rw [jump_diff]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e)]
  · left; rw [h, jump_diff]
    nlinarith [gap hm hw hv, sq_nonneg w]

/-- Either some step lost strictly, or all initial segments are prescribed. -/
theorem walk_bound {m w : ℤ} {π : ℕ → Pt} {b : Pt} {k : ℤ}
    (hm : 0 < m) (hw : Dir m w) (start : π 0 = point w b k 0)
    (n : ℕ) (hπ : Walk m π n) :
    score w (π n) < score w b + n*w^2 ∨
    ∀ i ≤ n, π i = point w b k i := by
  induction n with
  | zero =>
    right
    intro i hi
    have e : i = 0 := by omega
    simpa only [e, Nat.cast_zero] using start
  | succ n ih =>
    have s := best_step hm hw (hπ n (by omega))
    have le : score w (π (n+1)) ≤ score w (π n) + w^2 := by
      rcases s with h | h
      · exact h.le
      · rw [h, jump_diff]; linarith
    rcases ih (fun i hi => hπ i (by omega)) with h | h
    · left; rw [Nat.cast_succ]; linarith
    rcases s with e | e
    · left; rw [Nat.cast_succ]; rw [h n le_rfl, at_point] at e; linarith
    · right
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · rw [he, e, h n le_rfl, Nat.cast_succ, next_point]
      · exact h i (by omega)

/-- Endpoints on the same band at opposite ends may use arbitrary leaf
indices k and l. A route no longer than f steps forces the same index and
is the pointwise straight route. Even steps outside the finite grid are
allowed for the competing walk. -/
theorem shortest_grid {m w : ℤ} {π : ℕ → Pt} {b : Pt} {k l : ℤ} {n f : ℕ}
    (hm : 0 < m) (hw : Dir m w) (start : π 0 = point w b k 0)
    (stop : π n = point w b l f) (hπ : Walk m π n) (len : n ≤ f) :
    n = f ∧ k = l ∧ ∀ i ≤ n, π i = point w b k i := by
  have le : (n : ℤ) * w^2 ≤ (f : ℤ) * w^2 :=
    mul_le_mul_of_nonneg_right (by omega) (sq_nonneg w)
  rcases walk_bound hm hw start n hπ with h | h
  · rw [stop, at_point] at h
    linarith
  have he := h n le_rfl
  rw [stop] at he
  have eq := congrArg (score w) he
  rw [at_point, at_point] at eq
  have nw : 0 < w := by linarith [hw.1]
  have nf : (f : ℤ) = n :=
    mul_right_cancel₀ (pow_ne_zero 2 nw.ne') (add_left_cancel eq)
  have hn : n = f := by omega
  subst f
  have hx := congrArg Prod.fst he
  simp only [point] at hx
  exact ⟨rfl,by linarith,h⟩

end OptimalInner.Core
