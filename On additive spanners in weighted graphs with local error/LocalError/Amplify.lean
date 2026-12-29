import LocalError.PlusFour
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LocalError.Network
open Finset
variable {V : Type} [DecidableEq V] {N : Network V}

/-- Lemma 7. A and B can be any fixed nonnegative allowances,
including K*n^a and k*n^b. The slack premise gives the residual set.
No nonzero base size or integrality assumption on the cutoff is needed. -/
theorem lemma7 (P : Finset (V × V)) (pstar A B c α e : ℝ)
    (hp : 0 ≤ pstar) (hB : 0 ≤ B) (hc : 0 < c) (ha : 0 < α) (ha' : α ≤ 1)
    (base : ∀ Q ⊆ P, (Q.card:ℝ) ≤ pstar → ∃ H, N.Spans Q H e ∧ (H.card:ℝ) ≤ A)
    (slack : ∀ Q ⊆ P, pstar < (Q.card:ℝ) →
      ∃ H S, N.Valid H ∧ (H.card:ℝ) ≤ B * (Q.card:ℝ)^c ∧ S ⊆ Q ∧
        (S.card:ℝ) ≤ (1-α)*Q.card ∧ ∀ z ∈ Q, z ∉ S → N.Good H z e) :
    ∃ H, N.Spans P H e ∧ (H.card:ℝ) ≤ A + B * (P.card:ℝ)^c / (1-(1-α)^c) := by
  let q := (1-α)^c
  have den : 0 < 1-q := sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr ha') (by linarith) hc)
  have aux (Q : Finset (V × V)) (hQ : Q ⊆ P) :
      ∃ H, N.Spans Q H e ∧ (H.card:ℝ) ≤ A + B*(Q.card:ℝ)^c/(1-q) := by
    induction Q using Finset.strongInductionOn with
    | _ Q ih =>
      by_cases h : (Q.card:ℝ) ≤ pstar
      · obtain ⟨H,hH,hA⟩ := base Q hQ h
        exact ⟨H,hH,hA.trans (le_add_of_nonneg_right (by positivity))⟩
      obtain ⟨H,S,hH,hsize,hS,hs,hg⟩ := slack Q hQ (lt_of_not_ge h)
      have hpos : 0 < (Q.card:ℝ) := hp.trans_lt (lt_of_not_ge h)
      have hlt : S.card < Q.card := by
        exact_mod_cast hs.trans_lt (mul_lt_of_lt_one_left hpos (by linarith))
      have hsub : S ⊂ Q := ⟨hS,fun h' => (not_le_of_gt hlt) (card_le_card h')⟩
      obtain ⟨K,hK,hk⟩ := ih S hsub (hS.trans hQ)
      refine ⟨H ∪ K,join hH hK hg,?_⟩
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hs hc.le
      rw [Real.mul_rpow (sub_nonneg.mpr ha') (Nat.cast_nonneg _)] at hpow
      have hcard : ((H ∪ K).card:ℝ) ≤ H.card + (K.card:ℝ) := by exact_mod_cast card_union_le H K
      calc
        _ ≤ B*(Q.card:ℝ)^c + (A + B*(S.card:ℝ)^c/(1-q)) := hcard.trans (add_le_add hsize hk)
        _ ≤ B*(Q.card:ℝ)^c + (A + B*(q*(Q.card:ℝ)^c)/(1-q)) := by
          exact add_le_add le_rfl (add_le_add le_rfl
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB) den.le))
        _ = _ := by field_simp; ring
  exact aux P Subset.rfl

end LocalError.Network
