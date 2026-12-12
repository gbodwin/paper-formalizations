import OnlineReachabilityPreservers.ComparisonEnvelope

/-! The printed half maximum in Lemma 39, with output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k H B C : ℕ}

/-- Uniform comparison for arbitrary simple indexed half-free inputs.
A full indexed maximum always exists at positive budgets. -/
def Ratio (k C : ℕ) : Prop :=
  ∀ ⦃n p B : ℕ⦄, 0 < n → 0 < p → FullMaximum n p k B →
    ∀ rows : Family n p, (∀ i, (rows i).Nodup) → HalfBridgeFree (Before rows) k →
      mass rows ≤ C * B

/-- At every feasible exact count, choose a literal maximizer and a
literal full witness within both budgets. Only the former is half-free
by hypothesis. The witness obeys all four output-average bounds. -/
def Printed (k C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → (∃ rows : Family n p, LiteralHalf k rows) →
    ∃ H T, HalfMaximum n p k H ∧ Witness n p k T ∧ T ≤ H ∧ H ≤ C*T

theorem FullMaximum.dense (full : FullMaximum n p k B) (hn : 0 < n) (hp : 0 < p) :
    max n p ≤ B := by
  obtain ⟨_,other,large,tall⟩ := full_exists hn hp k
  obtain ⟨rows,ss,free,rfl⟩ := other.1
  exact (max_le large tall).trans (full.2 rows ss free)

theorem Ratio.printed (ratio : Ratio k C) (two : 2 ≤ k) :
    Printed k ((C+1)*(18*fullFixedCutoffLoss k)) := by
  intro n p hn hp feasible
  obtain ⟨H,half,_,_⟩ := half_exists hp feasible
  obtain ⟨B,full,_,_⟩ := full_exists hn hp k
  obtain ⟨T,wit,cap,keep⟩ := envelope hn hp two half full
  obtain ⟨rows,h,rfl⟩ := half.1
  refine ⟨_,T,half,wit,cap.trans (min_le_left ..),?_⟩
  have bound := ratio hn hp full rows (fun i => (h.2.1 i).2) h.2.2
  rw [mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ keep)
  rw [Nat.add_mul,one_mul]
  rcases le_total (mass rows) B with left|right
  · rw [min_eq_left left]
    omega
  · rw [min_eq_right right]
    omega

theorem Printed.ratio (claim : Printed k C) (two : 2 ≤ k) :
    Ratio k (C+1) := by
  intro n p B hn hp full rows ss free
  have pay : p ≤ B := (le_max_right ..).trans (full.dense hn hp)
  obtain ⟨q,qp,kept,inj,valid,ok,under⟩ := distinctPaths_within_budget two true rows ss free
  change mass rows ≤ mass kept + p at under
  rw [Nat.add_mul,one_mul]
  refine under.trans (Nat.add_le_add ?_ pay)
  rcases Nat.eq_zero_or_pos q with rfl|pos
  · simp [mass]
  have fit : LiteralHalf k kept :=
    ⟨inj,fun i => ⟨List.length_pos_iff.mp (by have := (valid i).2; omega),(valid i).1⟩,ok⟩
  obtain ⟨H,T,half,wit,_,bound⟩ := claim hn pos ⟨kept,fit⟩
  obtain ⟨v,hv,a,ha,out,_,ne,good,_,rfl⟩ := wit
  exact ((half.2 kept fit).trans bound).trans
    (Nat.mul_le_mul_left _ (full.bound hv (ha.trans qp) out (fun i => (ne i).2) good))

/-- Fixed k. Both constants are independent of both budgets. The result
does not assert that either side holds. -/
theorem printed_iff_ratio (two : 2 ≤ k) :
    (∃ C, Printed k C) ↔ ∃ C, Ratio k C :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.ratio two⟩,fun ⟨_,h⟩ => ⟨_,h.printed two⟩⟩

end OnlineReachabilityPreservers.Comparison
