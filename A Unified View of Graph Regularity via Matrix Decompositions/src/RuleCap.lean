import RuleShort
import RuleScan
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open Algorithmic Learn Algorithmic.Quad
variable {V : Type} [Fintype V] (rule : Rule V)
open Algorithmic.Fast (Cap tol exponent table_cap)
variable (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ)
variable [Nonempty V]
omit [Nonempty V] in
theorem in_short (r) : r ∈ shortLengths rule A τ Q κ ↔
    r ∈ lengths A τ Q (certificate rule Q κ) ∧ r ≤ Fintype.card V := by
  simp only [shortLengths,lengths,mem_filter,mem_Icc]
  have hn : Fintype.card V ≤ Fintype.card V^2 := Nat.le_self_pow (by decide) _
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨⟨a,b.trans hn⟩,c⟩,b⟩,fun ⟨⟨⟨a,_⟩,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem fast_record (ht : 0 < τ) :
    match initial rule A τ Q κ with
    | some D => D = decompose rule Q κ A τ ∧ D.len ≤ Fintype.card V ∧ D.Bounded τ
    | none => Fintype.card V < (decompose rule Q κ A τ).len ∨ Fintype.card V = 1 := by
  let c := certificate rule Q κ
  by_cases hh : (lengths A τ Q c).Nonempty
  · obtain ⟨i,j,hi,hj,li,lj,eq⟩ := first A τ Q c hh
    unfold initial decompose
    dsimp only
    rw [eq]
    by_cases hs : (shortLengths rule A τ Q κ).Nonempty
    · rw [dite_eq_left hs]
      let S := shortLengths rule A τ Q κ
      let r := S.min' hs
      have hr := (in_short rule A τ Q κ r).mp (S.min'_mem hs)
      have ir : i = r := le_antisymm (li r hr.1) (S.min'_le i
        ((in_short rule A τ Q κ i).mpr ⟨hi,(li r hr.1).trans hr.2⟩))
      subst i
      let T := times A τ Q c r
      have tm : T.Nonempty := ⟨j,hj⟩
      have jt : j = T.min' tm := le_antisymm (lj _ (T.min'_mem tm)) (T.min'_le _ hj)
      subst j
      exact ⟨rfl,hr.2,trial_mass A τ Q (state_prob A τ Q c r _) r ht⟩
    · rw [dite_eq_right hs]
      exact Or.inl (lt_of_not_ge fun le => hs ⟨i,(in_short rule A τ Q κ i).mpr ⟨hi,le⟩⟩)
  · have h : ¬(shortLengths rule A τ Q κ).Nonempty := fun ⟨r,hr⟩ =>
      hh ⟨r,((in_short rule A τ Q κ r).mp hr).1⟩
    unfold initial decompose Algorithmic.search
    dsimp only
    rw [dite_eq_right h,dite_eq_right hh]
    change Fintype.card V < Fintype.card (V × V) ∨ Fintype.card V = 1
    rw [Fintype.card_prod]
    have p := Fintype.card_pos (α := V)
    by_cases e : Fintype.card V = 1
    · exact Or.inr e
    exact Or.inl (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < Fintype.card V by omega) p)
theorem cap {A : Mat V} {Q : Mat V → Cut V} {κ s a q : ℕ} {C ε w : ℝ}
    (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (hw : 0 < w) (he : 0 < ε) (ha : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (den : 2/ε ≤ q) (hs : Calibrated.budget a q ≤ s)
    (pr : ∃ d, Pseudo A d s (C*w)) :
    Cap (initial rule A (tol κ ε w) Q κ) (Fast.factor κ a) q := by
  obtain ⟨d,hd⟩ := pr
  have hq' : 0 < q := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) den)
  have hp : 0 < Calibrated.budget a q := by unfold Calibrated.budget; positivity
  have ht : 0 < tol κ ε w := by unfold tol; positivity
  have slope : C*w ≤ Real.sqrt (Calibrated.budget a q) * tol κ ε w / 2 := by
    have de := (div_le_iff₀ he).mp den
    have h := mul_le_mul_of_nonneg_left de (Nat.cast_nonneg a)
    unfold Calibrated.budget tol
    push_cast
    rw [Real.sqrt_sq (by positivity)]
    field_simp
    linarith only [h,hc]
  have len := short_list rule vec hk hq ht hp (pseudo_mono A hd hs) slope
  rw [show 4*L κ^2*Calibrated.budget a q = Fast.factor κ a*q^2 by
    unfold Calibrated.budget Fast.factor; ring] at len
  have hr := fast_record rule A _ Q κ ht
  cases e : initial rule A (tol κ ε w) Q κ <;> rw [e] at hr
  · have gt : Fintype.card V < Fast.factor κ a * q^2 := by
      rcases hr with h|h
      · exact h.trans_le len
      · rw [h]
        have big : 0 < (L κ)^2 * a^2 * q^2 := by unfold L H; positivity
        unfold Fast.factor
        rw [mul_assoc 4,mul_assoc 4]
        omega
    exact ⟨gt,by rw [card_univ,Fintype.card_finset]; exact Nat.pow_le_pow_right (by decide) gt.le⟩
  · rw [hr.1]
    exact table_cap (guarantee A _ Q (certificate rule Q κ) ht (Nat.cast_nonneg _) hq).2.1 len

end GraphRegularity.Rule
