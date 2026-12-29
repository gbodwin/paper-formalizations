import OracleRestriction
import RationalSelector
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Arithmetic
open Quad

variable {V : Type} [Fintype V] [Nonempty V] {A : Mat V} {τ : ℝ}
variable {Q : Mat V → Cut V} {κ : ℕ}

theorem guaranteed (ha : RatVec A) (ht : τ ∈ R) (hp : 0 < τ) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ) :
    let D := decompose Q κ A τ
    Valid D ∧ RatVec D.F ∧ RatVec (D.R A) ∧
    (∀ i, 0 < D.e i) ∧ 1 ≤ D.len ∧ D.len ≤ Fintype.card V ^ 2 ∧
    D.Bounded (max τ (norm₁ A)) ∧ (∀ C, |rect (D.R A) C| ≤ κ * (2*τ)) ∧
    A = full D.e D.F + D.R A := by
  obtain ⟨Q',eq,good⟩ := extend hk hq
  rw [invariant ha ht eq]
  obtain ⟨v,f,r⟩ := rational_output (Q := Q') (κ := κ) ha ht
  exact ⟨v,f,r,Quad.output A hp good⟩

theorem compressed (ha : RatVec A) (ht : τ ∈ R) (hp : 0 < τ) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ) (vec : ∀ M : Mat V, VectorEstimate M)
    {s : ℕ} {d : V → ℝ} {B : ℝ} (hs : 0 < s) (h : Pseudo A d s B)
    (hb : B ≤ Real.sqrt s * τ / 2) : (decompose Q κ A τ).len ≤ 4*(L κ)^2*s := by
  obtain ⟨Q',eq,good⟩ := extend hk hq
  rw [invariant ha ht eq]
  exact short_list vec hk good hp hs h hb

/-- All ordinary queries to Q during one outer trial, including the final test
and an optional certificate query. The inner pivots reuse this last reading. -/
def calls (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (z : V → ℝ) (r : ℕ) :=
  ((List.range (r+1)).map fun i => (trial A τ Q z i).R A) ++
    if passed A τ Q r z then [] else [had A (trial A τ Q z r).F]

theorem queries (ha : RatVec A) (ht : τ ∈ R) (r t : ℕ) :
    let z := state A τ Q (certificate Q κ) r t
    (calls A τ Q z r).length ≤ r+2 ∧ ∀ M ∈ calls A τ Q z r, RatVec M := by
  intro z
  have valid (i) := (trials_eq ha ht (outer A τ Q (certificate Q κ) r t)
    (state_prob A τ Q (certificate Q κ) r t) (Q' := Q) (fun _ _ => rfl) i).1
  constructor
  · unfold calls
    split <;> simp
  intro M h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact residual ha (valid i)
  · split at h
    · contradiction
    · obtain rfl := List.mem_singleton.mp h
      exact fun i => R.mul_mem (ha i) (sums (valid r) i)

def budget (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ) :=
  ∑ r ∈ Icc 1 (Fintype.card V ^ 2), ∑ t ∈ range (trials (Fintype.card V)),
    (calls A τ Q (state A τ Q (certificate Q κ) r t) r).length

theorem call_bound (ha : RatVec A) (ht : τ ∈ R) :
    budget A τ Q κ ≤ Fintype.card V ^ 2 * (trials (Fintype.card V) * (Fintype.card V ^ 2 + 2)) := by
  apply le_trans (b := ∑ _ ∈ Icc 1 (Fintype.card V ^ 2),
    ∑ _ ∈ range (trials (Fintype.card V)), (Fintype.card V ^ 2 + 2))
  · exact sum_le_sum fun r hr => sum_le_sum fun t _ =>
      (queries (κ := κ) (Q := Q) ha ht r t).1.trans (Nat.add_le_add_right (mem_Icc.mp hr).2 _)
  · simp [Nat.card_Icc]

end GraphRegularity.Algorithmic.Arithmetic

namespace GraphRegularity.PositiveSelector
open Layers Appendix

theorem absolute {n : ℕ} {solve : Solver n} {A : QMat n} {d : V n → ℕ}
    (ha : ∀ p, 0 ≤ A p) (hs : solvesLP solve A d) (hw : 0 < W d) :
    ∃ D, select solve A d = some D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |ratio (matrix A) (costs d) C| ≤ |ratio (matrix A) (costs d) D| := by
  have nn (C : Pair n) : 0 ≤ ratio (matrix A) (costs d) C := by
    apply div_nonneg _ (Real.sqrt_nonneg _)
    exact sum_nonneg fun i _ => by split; exact Rat.cast_nonneg.mpr (ha i); exact le_rfl
  obtain ⟨D,sel,p,q,maxim⟩ := theorem19 ha hs hw
  refine ⟨D,sel,p,q,fun C u v => ?_⟩
  rw [abs_of_nonneg (nn C),abs_of_nonneg (nn D)]
  exact maxim C u v

end GraphRegularity.PositiveSelector
