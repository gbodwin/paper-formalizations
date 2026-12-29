import Mathlib.Algebra.BigOperators.Ring.Finset
import PathDiscrepancy.Upper
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

/-! Finite sample counting for Observations 3.2–3.3 and Theorem 5.2. -/
namespace PathDiscrepancy
open Finset
universe u

def signedSum {X : Type*} (T : Finset X) (a : X → ℤ) (c : X → Bool) : ℤ :=
  ∑ x ∈ T, a x * sign (c x)

/-- Proposition 3.11, external input in fair-sign form. Use independent fair signs
on F, recenter each nonzero term and weaken exp(-r) to 2^(-r). The zero row
has no bad samples. The same finite sample space is used for all tests. -/
def SignTail : Prop :=
  ∀ {X : Type u} (F : Finset X), ∃ Ω : Finset (X → Bool), Ω.Nonempty ∧
    ∀ T ⊆ F, ∀ a : X → ℤ, (∀ x ∈ T, |a x| ≤ 1) → ∀ r : ℕ,
      2^r * (Ω.filter (fun c => 2 * T.card * r < (signedSum T a c).natAbs^2)).card
        ≤ 2 * Ω.card

/-- Union bound, with the event threshold squared. -/
theorem simultaneous (tail : SignTail.{u}) {X : Type u} {I : Type*}
    (F : Finset X) (P : Finset I) (T : I → Finset X) (a : I → X → ℤ)
    (sub : ∀ i ∈ P, T i ⊆ F) (small : ∀ i ∈ P, ∀ x ∈ T i, |a i x| ≤ 1)
    (r : ℕ) (enough : 2 * P.card < 2^r) :
    ∃ c : X → Bool, ∀ i ∈ P, (signedSum (T i) (a i) c).natAbs^2 ≤ 2 * (T i).card * r := by
  classical
  obtain ⟨Ω, pos, estimate⟩ := tail F
  let bad := fun i => Ω.filter (fun c => 2 * (T i).card * r < (signedSum (T i) (a i) c).natAbs^2)
  have few : (P.biUnion bad).card < Ω.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^r))
    calc
      _ ≤ 2^r * ∑ i ∈ P, (bad i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ P, 2^r * (bad i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ P, 2 * Ω.card :=
        sum_le_sum fun i hi => estimate _ (sub i hi) _ (small i hi) r
      _ = 2 * P.card * Ω.card := by simp [mul_assoc, mul_left_comm]
      _ < 2^r * Ω.card := Nat.mul_lt_mul_of_pos_right enough (card_pos.mpr pos)
  obtain ⟨c, hc, ok⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨c, fun i hi => le_of_not_gt fun h => ok ?_⟩
  exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hc, h⟩⟩

/-- Observations 3.2–3.3, at arbitrary restriction Y. A row with at most D
vertices contributes at most 2Dr to the squared bound. -/
theorem random_rows (tail : SignTail.{u}) {V : Type u} [DecidableEq V]
    (Y : Finset V) (P : Finset (List V)) (r : ℕ) (enough : 2 * P.card < 2^r) :
    ∃ c : V → Bool, ∀ p ∈ P, (linearAnswer Y p.toFinset c).natAbs^2 ≤
      2 * (Y ∩ p.toFinset).card * r := by
  obtain ⟨c,h⟩ := simultaneous tail Y P (traceSet Y) (fun _ _ => 1)
    (fun _ _ => inter_subset_left) (by simp) r enough
  exact ⟨c, fun p hp => by simpa [linearAnswer_eq, signedSum, traceSet] using h p hp⟩

end PathDiscrepancy
