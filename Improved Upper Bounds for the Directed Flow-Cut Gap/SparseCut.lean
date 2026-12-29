import Threshold
noncomputable section
namespace Directed.Accepted
open Finset
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
  {g : Edge.Graph V E} {P : Finset (V × V)} {c ℓ : E → ℝ} {δ : V × V → ℝ}

/-- Directed sparsest-cut LP, unit pair demands. The total fractional weight
in the square-root term is explicitly attached to the threshold instance. -/
theorem sparse (hc : ∀ e, 0 ≤ c e) (hl : ∀ e, 0 ≤ ℓ e)
    (nn : ∀ j ∈ P, 0 ≤ δ j) (unit : 1 ≤ ∑ j ∈ P, δ j)
    (path : ∀ j ∈ P, ∀ S, Edge.Walk g S j.1 j.2 → δ j ≤ ∑ e ∈ S, ℓ e) :
    ∃ t : ℝ, 0 < t ∧
      let D := top P δ t
      D.Nonempty ∧ D ⊆ P ∧ 1 ≤ t*D.card*(P.card.log2+2) ∧
      (∃ u : E → ℝ, ∃ f : ↥(Edge.rows g D) → ℝ, Optimal c u f) ∧
      ∃ X : Finset E, Hits (Edge.rows g D) X ∧
        ∀ (u : E → ℝ) (f : ↥(Edge.rows g D) → ℝ), Optimal c u f →
          ∀ r s : ℝ, 1 ≤ r → (Fintype.card V:ℝ) ≤ r^3 → 0 ≤ s → ∑ e, u e ≤ s^2 →
            (∑ e ∈ X, c e) / D.card ≤
            bill c ℓ * (P.card.log2+2) * (slack (Fintype.card V)*min r s) := by
  obtain ⟨t,ht,live,frac⟩ := threshold nn unit
  let D := top P δ t
  let w := fun e => ℓ e/t
  have hw : ∀ e, 0 ≤ w e := fun i => div_nonneg (hl i) ht.le
  have cov : Covers (Edge.rows g D) w := by
    apply Edge.covers_iff.mpr
    intro j hj S a
    obtain ⟨jp,hi⟩ := mem_filter.mp hj
    unfold w
    rw [show (∑ e ∈ S, ℓ e / t) = (∑ e ∈ S, ℓ e) / t from by simp only [div_eq_mul_inv, sum_mul],le_div_iff₀ ht,one_mul]
    exact hi.trans (path j jp S a)
  obtain ⟨f,u,o⟩ := strong hc cov.no_empty
  obtain ⟨X,x⟩ := (winners_iff (c:=c)).mpr cov.no_empty
  have hx : Hits (Edge.rows g D) X := (mem_winners.mp x).1
  refine ⟨t,ht,live,filter_subset ..,frac,⟨u,f,o⟩,X,hx,?_⟩
  intro v q opt r s hr hn hs hW
  have le := (edge_gap hc hr hn hs hW opt x).2.2.1
  have cost := weak opt.1 hw cov
  have e : bill c w = bill c ℓ / t := by
    unfold bill w
    simp only [div_eq_mul_inv,sum_mul,mul_assoc]
  rw [e] at cost
  have p : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr live)
  have b : 0 ≤ bill c ℓ := sum_nonneg fun i _ => mul_nonneg (hc i) (hl i)
  have sc : 0 ≤ (slack (Fintype.card V):ℝ)*min r s := mul_nonneg (zero_le_one.trans (slack_one _))
    (le_min (zero_le_one.trans hr) hs)
  apply (div_le_iff₀ p).mpr
  apply le.trans
  apply le_trans (mul_le_mul_of_nonneg_right cost sc)
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  have z : 1 ≤ t * D.card * (P.card.log2+2) := frac
  exact (le_mul_of_one_le_right (mul_nonneg b sc) z).trans_eq (by ring)
end Directed.Accepted
