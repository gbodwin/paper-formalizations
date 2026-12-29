import Extension.Plateau
import Consequences.Comparison
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Consequences
noncomputable section

/-- The abstract's tight +2 claim, on an entire constant-factor window.
The square and cube inequalities avoid rounding a real power. -/
theorem window (B : ℕ) (hb : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead 2*2^2 ≤ N → 1 ≤ X → X ≤ N^2 →
    N^3 ≤ B*X^2 → X^2 ≤ B*N^3 →
    (∀ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X →
      ∃ H, Spans G H P 2 ∧ H.edgeFinset.card^3 ≤ 1000*B*X^3) ∧
    (∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
      ∀ H, Spans G H P 2 → (X : ℝ)^2 ≤ R*(H.edgeFinset.card : ℝ)^2) := by
  obtain ⟨C,hc,h⟩ := plateau (k := 2) (b := 2) (by decide) (by decide)
  refine ⟨B*C,by positivity,?_⟩
  intro N X hn hx cap left right
  constructor
  · intro G P hp
    obtain ⟨H,sp,up⟩ := pairwise_two G P
    rw [Fintype.card_fin,hp,mul_pow] at up
    exact ⟨H,sp,up.trans ((Nat.mul_le_mul_right X (Nat.mul_le_mul_left (10^3) left)).trans_eq
      (by ring))⟩
  obtain ⟨G,P,sz,hard⟩ := h N X hn hx cap
  refine ⟨G,P,sz,?_⟩
  intro H sp
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hard H sp) (Nat.cast_nonneg B))
  have l : X^2 ≤ B*min (X^2) (N^3) := by
    rcases le_total (X^2) (N^3) with le|le
    · rw [min_eq_left le]; exact Nat.le_mul_of_pos_left _ hb
    · rw [min_eq_right le]; exact right
  exact_mod_cast l

/-- The all-pairs upper input here is explicitly external, from p. 842. -/
theorem sync {C : ℝ}
    (standard : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ∃ H, Spans G H univ 2 ∧ (H.edgeFinset.card : ℝ)^2 ≤ C*(n : ℝ)^3) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead 2*2^2 ≤ N → 1 ≤ X → X ≤ N^2 →
    N^3 ≤ X^2 →
    (∀ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)),
      ∃ H, Spans G H P 2 ∧ (H.edgeFinset.card : ℝ)^2 ≤ C*(N : ℝ)^3) ∧
    (∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
      ∀ H, Spans G H P 2 → (N : ℝ)^3 ≤ R*(H.edgeFinset.card : ℝ)^2) := by
  obtain ⟨C',hc,h⟩ := plateau (k := 2) (b := 2) (by decide) (by decide)
  refine ⟨C',hc,?_⟩
  intro N X hn hx cap left
  constructor
  · intro G P
    obtain ⟨H,sp,up⟩ := standard N G
    exact ⟨H,⟨sp.1,fun p _ => sp.2 p (mem_univ p)⟩,up⟩
  obtain ⟨G,P,sz,hard⟩ := h N X hn hx cap
  refine ⟨G,P,sz,?_⟩
  intro H sp
  have h' := hard H sp
  rwa [min_eq_right (by exact_mod_cast left : (N:ℝ)^(2+1:ℕ) ≤ (X:ℝ)^2)] at h'

/-- A lone Ω monomial can be strictly weaker than the hypothesized scale. -/
theorem weak_reading (C : ℝ) (d : ℕ) :
    Family 1 0 2 2 ∧ ∃ n : ℕ, d ≤ n ∧ 2 ≤ n ∧
      C*((n:ℝ)^(1:ℝ)*(n:ℝ)^(0:ℝ)) < (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(4/3:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max C ((d:ℝ)+2))
  have l := (le_max_left ..).trans_lt hn
  have r := (le_max_right ..).trans_lt hn
  have le : d+2 < n := by exact_mod_cast r
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨lineFamily,n,by omega,by omega,?_⟩
  rw [Real.rpow_zero,Real.rpow_one,mul_one,← Real.rpow_add np, show (2/3:ℝ)+4/3=2 by norm_num,
    Real.rpow_two,sq]
  exact mul_lt_mul_of_pos_right l np
end
end Consequences
