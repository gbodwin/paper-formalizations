import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

noncomputable section
namespace Notes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

structure Geometry (E : Type*) [AddCommGroup E] [Module ℝ E] where
  dot : E → E → ℝ
  comm : ∀ a b, dot a b = dot b a
  add : ∀ a b c, dot (a + b) c = dot a c + dot b c
  scale : ∀ (r : ℝ) a b, dot (r • a) b = r * dot a b
  nn : ∀ a, 0 ≤ dot a a
  definite : ∀ a, dot a a = 0 → a = 0

structure Budget (E : Type*) [AddCommGroup E] [Module ℝ E] where
  fits : ℕ → E → Prop
  zero : ∀ k, fits k 0
  add : ∀ {i j a b}, fits i a → fits j b → fits (i+j) (a+b)
  scale : ∀ {i a}, fits i a → ∀ r : ℝ, fits i (r • a)
  mono : ∀ {i j a}, i ≤ j → fits i a → fits j a

def steps (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => steps f i + f (steps f i)

theorem steps_mono (f : ℕ → ℕ) : Monotone (steps f) :=
  monotone_nat_of_le_succ fun i => by rw [steps]; exact Nat.le_add_right _ _

def rounds (e : ℝ) := ⌊1 / e ^ 2⌋₊

namespace Geometry
variable (g : Geometry E) (b : Budget E)

def size (a : E) := Real.sqrt (g.dot a a)

theorem size_nn (a : E) : 0 ≤ g.size a := Real.sqrt_nonneg _
theorem size_sq (a : E) : g.size a ^ 2 = g.dot a a := Real.sq_sqrt (g.nn a)

theorem zero_left (a : E) : g.dot 0 a = 0 := by
  simpa using g.scale 0 a a

theorem sub (a b c : E) : g.dot (a-b) c = g.dot a c - g.dot b c := by
  have h := g.add (a-b) b c
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- A projection Q onto a permitted line is itself permitted and R-Q is
orthogonal to Q. Zero is included for every budget. -/
def values (k : ℕ) (R : E) :=
  {v : ℝ | ∃ Q, b.fits k Q ∧ g.dot R Q = g.dot Q Q ∧ g.size Q = v}

def restricted (k : ℕ) (R : E) := sSup (g.values b k R)

theorem pyth {R Q : E} (h : g.dot R Q = g.dot Q Q) :
    g.dot (R-Q) (R-Q) + g.dot Q Q = g.dot R R := by
  rw [g.sub, g.comm R (R-Q), g.comm Q (R-Q), g.sub, g.sub, g.comm Q R, h]
  ring

theorem zero_mem (k : ℕ) (R : E) : 0 ∈ g.values b k R :=
  ⟨0, b.zero k, by rw [g.comm, g.zero_left, g.zero_left], by simp [size, g.zero_left]⟩

theorem bounded (k : ℕ) (R : E) : BddAbove (g.values b k R) := by
  refine ⟨g.size R, ?_⟩
  rintro _ ⟨Q, _, h, rfl⟩
  exact Real.sqrt_le_sqrt (by linarith [g.pyth h, g.nn (R-Q)])

theorem restricted_nn (k : ℕ) (R : E) : 0 ≤ g.restricted b k R :=
  le_csSup (g.bounded b k R) (g.zero_mem b k R)

theorem test {k : ℕ} {M : E} (hm : b.fits k M) (R : E) :
    |g.dot M R| ≤ g.restricted b k R * g.size M := by
  by_cases hz : g.dot M M = 0
  · rw [g.definite M hz, g.zero_left, abs_zero]
    exact mul_nonneg (g.restricted_nn b k R) (g.size_nn _)
  let r := g.dot M R / g.dot M M
  have hc : r * g.dot M M = g.dot M R := div_mul_cancel₀ _ hz
  have hq : g.dot R (r • M) = g.dot (r • M) (r • M) := by
    rw [g.comm, g.scale, g.scale, g.comm M (r • M), g.scale, hc]
  have hu : g.size (r • M) ≤ g.restricted b k R :=
    le_csSup (g.bounded b k R) ⟨_, b.scale hm r, hq, rfl⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (g.size_nn M))
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (g.size_nn _) (g.size_nn _))).mp
  rw [sq_abs, mul_pow, g.size_sq, g.size_sq, g.scale, g.comm M (r • M), g.scale, ← hc]
  ring

/-- Stop at a scheduled budget. No monotonicity of f or attainment of a supremum is needed. -/
theorem greedy (A : E) {e : ℝ} (he : 0 < e) (f : ℕ → ℕ) :
    ∃ i : ℕ, (i : ℝ) < 1 / e^2 ∧ ∃ B, b.fits (steps f i) B ∧
      g.restricted b (f (steps f i)) (A-B) ≤ e * g.size A := by
  by_contra fail
  have run (i : ℕ) : ∃ B, b.fits (steps f i) B ∧
      (i = 0 ∧ B = 0 ∨ g.dot (A-B) (A-B) + i * (e * g.size A)^2 < g.dot A A) := by
    induction i with
    | zero => exact ⟨0, b.zero _, Or.inl ⟨rfl, rfl⟩⟩
    | succ i ih =>
      obtain ⟨B,hB,h⟩ := ih
      have hi : (i : ℝ) < 1 / e^2 := by
        rcases h with ⟨rfl, _⟩ | hl
        · simp [sq_pos_of_pos he]
        rw [mul_pow, g.size_sq] at hl
        apply (lt_div_iff₀ (sq_pos_of_pos he)).mpr
        by_contra! bad
        nlinarith [g.nn (A-B), mul_le_mul_of_nonneg_right bad (g.nn A)]
      have hn : ¬ g.restricted b (f (steps f i)) (A-B) ≤ e * g.size A :=
        fun ok => fail ⟨i,hi,B,hB,ok⟩
      obtain ⟨v,⟨Q,hQ,hproj,rfl⟩,hv⟩ := exists_lt_of_lt_csSup
        (show (g.values b (f (steps f i)) (A-B)).Nonempty from ⟨_,g.zero_mem b _ _⟩)
        (lt_of_not_ge hn)
      refine ⟨B+Q,b.add hB hQ,Or.inr ?_⟩
      have hsq := pow_lt_pow_left₀ hv (mul_nonneg he.le (g.size_nn A)) (by decide : 2 ≠ 0)
      rw [g.size_sq] at hsq
      rw [← sub_sub, Nat.cast_succ]
      have hp := g.pyth hproj
      rcases h with ⟨rfl,rfl⟩ | hl
      · simp only [sub_zero, Nat.cast_zero] at hp ⊢
        linarith
      · linarith
  obtain ⟨B,hB,h⟩ := run (rounds e + 1)
  rcases h with ⟨h,_⟩ | hl
  · omega
  have hle : 1 ≤ (↑(rounds e + 1 : ℕ) : ℝ) * e^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos he)).mp
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  rw [mul_pow, g.size_sq] at hl
  nlinarith [g.nn (A-B), mul_le_mul_of_nonneg_right hle (g.nn A)]

theorem strong (A : E) {e : ℝ} (he : 0 < e) (f : ℕ → ℕ) :
    ∃ k ≤ steps f (rounds e), ∃ B, b.fits k B ∧
      g.restricted b (f k) (A-B) ≤ e * g.size A := by
  obtain ⟨i,hi,B,hB,h⟩ := g.greedy b A he f
  exact ⟨_,steps_mono f (Nat.le_floor hi.le),B,hB,h⟩

theorem weak (A : E) {e : ℝ} (he : 0 < e) {k : ℕ} (hk : 0 < k) :
    ∃ j : ℕ, (j : ℝ) < k / e^2 ∧ ∃ B, b.fits j B ∧
      g.restricted b k (A-B) ≤ e * g.size A := by
  obtain ⟨i,hi,B,hB,h⟩ := g.greedy b A he (fun _ => k)
  refine ⟨_,?_,B,hB,h⟩
  have hs (n : ℕ) : steps (fun _ => k) n = n*k := by
    induction n with
    | zero => simp [steps]
    | succ n ih => rw [steps, ih, Nat.succ_mul]
  rw [hs, Nat.cast_mul]
  convert mul_lt_mul_of_pos_right hi (show (0:ℝ) < k by exact_mod_cast hk) using 1
  ring

end Geometry
end Notes
