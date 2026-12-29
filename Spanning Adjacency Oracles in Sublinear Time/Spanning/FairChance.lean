import Spanning.GuardedUpper

namespace Spanning.Scales
open Finset
variable {T : Type} [Fintype T] {n c : ℕ}

open Classical in
noncomputable def chance (P : T → Prop) : ℝ :=
  ((univ.filter P).card:ℝ)/Fintype.card T

open Classical in
theorem chance_complement (P : T → Prop) (ht : 0 < Fintype.card T) :
    chance P + chance (fun z => ¬ P z) = 1 := by
  unfold chance
  rw [← add_div,← Nat.cast_add,card_filter_add_card_filter_not,card_univ]
  exact div_self (by positivity)

theorem chance_mono {P Q : T → Prop} (h : ∀ z, P z → Q z) : chance P ≤ chance Q := by
  classical
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨m,u⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨m,h z u⟩

open Classical in
theorem high_chance (P B : T → Prop) (subset : ∀ z, ¬ P z → B z) (hn : 1 ≤ n) (ht : 0 < Fintype.card T)
    (bad : (univ.filter B).card*n^c ≤ Fintype.card T) :
    1 - 1/(n:ℝ)^c ≤ chance P := by
  have u : chance (fun z => ¬ P z) ≤ 1/(n:ℝ)^c := by
    apply (chance_mono subset).trans
    have h : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold chance
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast bad
  linarith [chance_complement P ht]

/-- Uniform over all allowed instances of a fixed size. The exponent
is a single absolute positive integer, which suffices for v4 p. 6. -/
def High {A : ℕ → Type} (p : ∀ n, A n → ℝ) : Prop :=
  ∃ c N : ℕ, 0 < c ∧ 2 ≤ N ∧ ∀ n ≥ N, ∀ a : A n, 1 - 1/(n:ℝ)^c ≤ p n a

/-- A uniform soft upper bound on a nonnegative resource. -/
def Soft {A : ℕ → Type} (t b : ∀ n, A n → ℝ) : Prop :=
  ∃ C d N : ℕ, ∀ n ≥ N, ∀ a : A n,
    0 ≤ t n a ∧ t n a ≤ (C:ℝ)*((Nat.clog 2 n:ℝ)+1)^d*b n a

theorem soft_of_poly {A : ℕ → Type} {t b : ∀ n, A n → ℝ} {f : ℕ → ℕ}
    (p : Poly f) (h : ∀ n ≥ 2, ∀ a : A n, 0 ≤ t n a ∧ 0 ≤ b n a ∧
      t n a ≤ (f n:ℝ)*b n a) : Soft t b := by
  obtain ⟨C,d,N,r⟩ := p
  refine ⟨C,d,max 2 N,fun n hn a => ?_⟩
  obtain ⟨two,large⟩ := max_le_iff.mp hn
  obtain ⟨u,v,w⟩ := h n two a
  refine ⟨u,w.trans (mul_le_mul_of_nonneg_right ?_ v)⟩
  exact_mod_cast r n large

end Spanning.Scales
