import ShortcutComm.PathInput
import ShortcutComm.Disjointness

/-! Theorems 4 and 25. A common output is required only on the
success event. Neither party's output is subject to a size cap. -/

namespace ShortcutComm
noncomputable section
open Paths

/-- The pD-bit continuation is charged even on failed runs. -/
theorem cost_subtract {n D q : ℕ} {Q : Family (Fin n)} (hq : System Q)
    {S : Type} [Fintype S] {μ : Law S} {p : S → Task (Fin n)} {ρ : ℝ}
    (h0 : 0 ≤ ρ) (hr : ρ < 1/2) (hs : Solves μ p D ρ DAG) (hc : CappedCost p q DAG)
    (hp : (Q.card:ℝ) * D ≤ disjRate ρ / 2 * (edges Q).card) :
    disjRate ρ / 2 * (edges Q).card ≤ q := by
  obtain ⟨hd,hc'⟩ := reduce_law hq hc hs
  have h := disjLower h0 hr hd hc'
  rw [show Fintype.card (Index Q) = (edges Q).card from Fintype.card_coe _,
    Nat.cast_add,Nat.cast_mul] at h
  linarith

/-- Theorem 25, restricted to inputs whose union is a DAG. -/
theorem lower_dag (c : ℕ) (hc : 1 ≤ c) {ρ : ℝ} (h0 : 0 ≤ ρ) (hr : ρ < 1/2) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ δ * n →
      ∀ {S : Type} [Fintype S] (μ : Law S) (p : S → Task (Fin n)) (q : ℕ),
        Solves μ p D ρ DAG → CappedCost p q DAG → b * target c n D ≤ q := by
  have he : 0 < disjRate ρ / 2 := half_pos (disjRate_pos hr)
  obtain ⟨δ,b,hδ,hb,n₀,hw⟩ := pathInput c hc he
  refine ⟨δ,disjRate ρ / 2 * b,hδ,mul_pos he hb,n₀,?_⟩
  intro n hn D hD hu S _ μ p q hs hq
  obtain ⟨Q,hsys,hm,hp⟩ := hw n hn D hD hu
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hm he.le)
    (cost_subtract hsys h0 hr hs hq hp)

/-- Theorem 4, for the unrestricted domain of directed graphs. -/
theorem lower (c : ℕ) (hc : 1 ≤ c) {ρ : ℝ} (h0 : 0 ≤ ρ) (hr : ρ < 1/2) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ δ * n →
      ∀ {S : Type} [Fintype S] (μ : Law S) (p : S → Task (Fin n)) (q : ℕ),
        Solves μ p D ρ (fun _ => True) → CappedCost p q (fun _ => True) →
        b * target c n D ≤ q := by
  obtain ⟨δ,b,hδ,hb,n₀,hw⟩ := lower_dag c hc h0 hr
  refine ⟨δ,b,hδ,hb,n₀,?_⟩
  intro n hn D hD hu S _ μ p q hs hq
  exact hw n hn D hD hu μ p q (fun A B _ => hs A B trivial)
    (fun s A B _ => hq s A B trivial)

end
end ShortcutComm
