import ShortcutComm.Systems
import ShortcutComm.Target

/-! Lemma 24. Cardinalities are natural numbers. The constants δ and b
depend only on c and ε, before n, D or any protocol is chosen. -/

namespace ShortcutComm
open Grid Paths Budget
noncomputable section
namespace Budget

theorem constants (d : ℕ) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    0 < kappa d * ε / 2 ∧ kappa d * ε / 2 ≤ 1/2 := by
  have hk := kappa_pos d
  have hf := factor_ge d
  have h : kappa d ≤ 1 := by
    rw [kappa,inv_le_one₀ (by linarith : 0 < factor d)]
    linarith
  constructor
  · positivity
  · linarith [mul_le_of_le_one_right hk.le h1]

theorem large_system (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    {n D : ℕ} (hn : 8^(d+2) ≤ n) (hD : 1 ≤ D) (hu : (D:ℝ) ≤ δ * n) :
    ∃ Q : Family (Fin n), System Q ∧
      kappa d * (n + δ^d * target (d+1) n D) ≤ total Q ∧
      (Q.card:ℝ) * D ≤ δ * (n + δ^d * target (d+1) n D) := by
  let N := root (d+2) n
  have hN : 8 ≤ N := root_ge hn
  have hn' : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by decide)) hn
  obtain ⟨P,hp,hp',hl,hr⟩ := round hδ hδ' hN hD d
  obtain ⟨Q,hq,hc,ht⟩ := bridgeSystems
    (d := d) (root_pow (by omega) n) (root_pow (by omega) P)
    hN (root_nonneg _ _) hr hp hn'
  refine ⟨Q,hq,?_,?_⟩
  · apply le_trans _ ht
    rw [← scale_step]
    exact mul_le_mul_of_nonneg_left
      (by gcongr; unfold step; positivity) (kappa_pos d).le
  · have hqp : (Q.card:ℝ) ≤ P := by exact_mod_cast hc
    apply le_trans (mul_le_mul_of_nonneg_right (le_trans hqp hp') (Nat.cast_nonneg D))
    rw [add_mul,one_mul,show N = root (d+2) n from rfl,cost_step _ _ _ hD,pow_succ]
    linarith

theorem edges_bound {M m p D n : ℕ} {ε κ T : ℝ} (hD : 1 ≤ D)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hk : 0 < κ)
    (he : m + p = M) (hl : κ * (n + T) ≤ M)
    (hc : (p:ℝ) * D ≤ κ * ε / 2 * (n + T)) :
    κ * T / 2 ≤ m ∧ (p:ℝ) * D ≤ ε * m := by
  have he' : (m:ℝ) + p = M := by exact_mod_cast he
  have hp : (p:ℝ) * D ≤ ε * M / 2 := by
    linarith [mul_le_mul_of_nonneg_left hl hε.le]
  have hmd : (M:ℝ) / 2 ≤ m := by
    have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) hd,
      mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) M) h1]
  constructor
  · linarith [mul_nonneg hk.le (Nat.cast_nonneg (α := ℝ) n)]
  · linarith [mul_le_mul_of_nonneg_left hmd hε.le]

end Budget

/-- Lemma 24. The edge cardinality equals the sum of the path lengths
in edges by Paths.System.card. Unused vertices are isolated. -/
theorem pathInput (c : ℕ) (hc : 1 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ δ * n →
      ∃ Q : Family (Fin n), System Q ∧ b * target c n D ≤ (edges Q).card ∧
        (Q.card:ℝ) * D ≤ ε * (edges Q).card := by
  cases c with
  | zero => omega
  | succ d =>
    let e := min ε 1
    have he : 0 < e := lt_min hε (by norm_num)
    have he' : e ≤ 1 := min_le_right _ _
    let δ := kappa d * e / 2
    have hk := kappa_pos d
    obtain ⟨hδ,hδ'⟩ := constants d he he'
    refine ⟨δ,kappa d * δ^d / 2,hδ,by unfold δ; positivity,8^(d+2),?_⟩
    intro n hn D hD hu
    obtain ⟨Q,hq,hl,hp⟩ := large_system d hδ hδ' hn hD hu
    obtain ⟨hm,hb⟩ := edges_bound hD he he' hk hq.card hl hp
    refine ⟨Q,hq,?_,le_trans hb (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Nat.cast_nonneg _))⟩
    unfold δ
    linarith

end
end ShortcutComm
