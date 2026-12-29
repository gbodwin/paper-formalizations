import Unlayered.PrunedResults
namespace Unlayered.RealBounds
open Finset SimpleGraph
noncomputable section
variable {n : ℕ} {G H : Graph n} {P : Finset (Fin n × Fin n)} {b k : ℝ}

def Budget (H : Graph n) (b : ℝ) := ((edges H).card : ℝ) ≤ b*n
def HardAt (G : Graph n) (P : Finset (Fin n × Fin n)) (b d : ℝ) :=
  ∀ H ≤ G, Budget H b → ∃ p ∈ P, G.Reachable p.1 p.2 ∧
    (H.Reachable p.1 p.2 → (G.dist p.1 p.2 : ℝ) + d ≤ H.dist p.1 p.2)

theorem round_budget (h : Budget H b) : (edges H).card ≤ ⌈b⌉₊*n := by
  exact_mod_cast le_trans h (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (Nat.cast_nonneg n))

theorem lift {d : ℕ} (h : Hard G P ⌈b⌉₊ d) : HardAt G P b d := by
  intro H hs hb
  obtain ⟨p,hp,hr,hg⟩ := h H hs (round_budget hb)
  refine ⟨p,hp,hr,?_⟩
  intro ht
  rw [← hr.coe_dist_eq_edist,← ht.coe_dist_eq_edist,← ENat.natCast_add,
    ENat.natCast_le_natCast] at hg
  exact_mod_cast hg

/-- Theorem 5 for real linear budgets, with the seventh power cleared. -/
theorem theorem5 :
    ∃ A B : ℕ, ∀ b : ℝ, B ≤ b → ∀ N : ℕ, ∃ n ≥ N, ∃ (G : Graph n) (d : ℝ),
      0 ≤ d ∧ (n : ℝ) ≤ ((A : ℝ)*b^80*d)^7 ∧ HardAt G univ b d := by
  obtain ⟨A,C,h⟩ := Round.Pruned.theorem5
  refine ⟨A*2^80,max C 1,?_⟩
  intro b hb N
  have hc : C ≤ ⌈b⌉₊ := by
    exact_mod_cast le_trans ((Nat.cast_le.mpr (le_max_left C 1)).trans hb) (Nat.le_ceil b)
  have hb' : 1 ≤ b := by exact le_trans (by exact_mod_cast le_max_right C 1) hb
  have hu : (⌈b⌉₊ : ℝ) ≤ 2*b := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ b)]
  obtain ⟨n,hn,G,d,hd,hh⟩ := h _ hc N
  refine ⟨n,hn,G,d,Nat.cast_nonneg _,?_,lift hh⟩
  have hs : (n : ℝ) ≤ ((A : ℝ)*(⌈b⌉₊ : ℝ)^80*d)^7 := by exact_mod_cast hd
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc (A : ℝ) (2^80),← mul_pow]
  exact hs.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu 80) (Nat.cast_nonneg A)) (Nat.cast_nonneg d)) 7)

/-- Theorem 6 for an arbitrary sufficiently large real error and budget. -/
theorem theorem6 :
    ∃ C : ℕ, ∀ b : ℝ, C ≤ b → ∃ B : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ (G : Graph n)
      (P : Finset (Fin n × Fin n)), n ≤ B*P.card^2 ∧ P.card^2 ≤ B*n ∧ HardAt G P b b := by
  obtain ⟨C,h⟩ := Round.Pruned.theorem6
  refine ⟨C,?_⟩
  intro b hb
  have hc : C ≤ ⌈b⌉₊ := by exact_mod_cast hb.trans (Nat.le_ceil b)
  obtain ⟨B,hB⟩ := h _ hc
  refine ⟨B,?_⟩
  intro N
  obtain ⟨n,hn,G,P,hl,hu,hh⟩ := hB N
  refine ⟨n,hn,G,P,hl,hu,?_⟩
  intro H hH hs
  obtain ⟨p,hp,hr,hg⟩ := lift hh H hH hs
  exact ⟨p,hp,hr,fun ht => (add_le_add_right (Nat.le_ceil b) _).trans (hg ht)⟩
end
end Unlayered.RealBounds
