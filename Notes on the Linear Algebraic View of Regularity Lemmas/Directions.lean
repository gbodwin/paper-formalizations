import Notes.Core
noncomputable section
namespace Paths
open Notes
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Geometry E)

theorem projection (A B : E) (hb : B ≠ 0) (t : ℝ) :
    g.dot (A - t • B) B = 0 ↔ t = g.dot A B / g.dot B B := by
  rw [g.sub,g.scale,eq_div_iff (show g.dot B B ≠ 0 from fun h => hb (g.definite B h))]
  exact sub_eq_zero.trans eq_comm

theorem printed (A B : E) (hb : B ≠ 0) (t : ℝ) :
    g.dot (A - t • B) (t • B) = 0 ↔ t = 0 ∨ t = g.dot A B / g.dot B B := by
  rw [g.comm,g.scale,g.comm B,mul_eq_zero,projection g A B hb t]

variable (b : Budget E) (A : E) (e : ℝ) (f : ℕ → ℕ)
def Move (i : ℕ) (B Q : E) :=
  b.fits (f (steps f i)) Q ∧ g.dot (A-B) Q = g.dot Q Q ∧ e*g.size A < g.size Q
inductive Run : ℕ → E → Prop where
  | start : Run 0 0
  | step {i B Q} : Run i B → Move g b A e f i B Q → Run (i+1) (B+Q)

variable {g b A e f} {i : ℕ} {B : E}
theorem invariant (he : 0 < e) (r : Run g b A e f i B) :
    b.fits (steps f i) B ∧
      (i = 0 ∧ B = 0 ∨ g.dot (A-B) (A-B) + i * (e*g.size A)^2 < g.dot A A) := by
  induction r with
  | start => exact ⟨b.zero _,Or.inl ⟨rfl,rfl⟩⟩
  | @step i B Q _ h ih =>
    obtain ⟨hQ,hproj,hv⟩ := h
    refine ⟨b.add ih.1 hQ,Or.inr ?_⟩
    have hsq := pow_lt_pow_left₀ hv (mul_nonneg he.le (g.size_nn A)) (by decide : 2 ≠ 0)
    rw [g.size_sq] at hsq
    rw [← sub_sub,Nat.cast_succ]
    have hp := g.pyth hproj
    rcases ih.2 with ⟨rfl,rfl⟩ | hl
    · simp only [sub_zero,Nat.cast_zero] at hp ⊢
      linarith
    linarith

theorem length (he : 0 < e) (r : Run g b A e f i B) : (i:ℝ) < 1/e^2 := by
  rcases (invariant he r).2 with ⟨rfl,_⟩ | hl
  · simp [sq_pos_of_pos he]
  rw [mul_pow,g.size_sq] at hl
  apply (lt_div_iff₀ (sq_pos_of_pos he)).mpr
  by_contra! bad
  nlinarith [g.nn (A-B),mul_le_mul_of_nonneg_right bad (g.nn A)]

theorem terminal (he : 0 < e) (r : Run g b A e f i B) (stop : ¬ ∃ Q, Move g b A e f i B Q) :
    steps f i ≤ steps f (rounds e) ∧ b.fits (steps f i) B ∧
      g.restricted b (f (steps f i)) (A-B) ≤ e * g.size A := by
  refine ⟨steps_mono f (Nat.le_floor (length he r).le),(invariant he r).1,?_⟩
  apply csSup_le ⟨_,g.zero_mem b _ _⟩
  rintro _ ⟨Q,hQ,hq,rfl⟩
  exact le_of_not_gt fun h => stop ⟨Q,hQ,hq,h⟩
end Paths
