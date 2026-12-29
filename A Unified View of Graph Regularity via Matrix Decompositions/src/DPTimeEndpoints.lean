import DPTimeOracle
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast Algorithmic.Quad Algorithmic.Arithmetic Calibrated

variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {ε C : ℝ} {Q : Mat V → Cut V} {κ a s : ℕ}

/-- A shared evaluation of the three objectives. S is the ordered search and
preprocessing time. P is the price per candidate, comparison or scan slot.
The exponent is purely a function of the accuracy and fixed family constants. -/
theorem fast_costed (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ)
    (ha : RatVec A) (hr : ε ∈ R)
    (hn : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) (hm : 0 < m A)
    (he : 0 < ε) (hu : ε ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) (pr : paper A s C) (S P : ℕ) :
    let τ := tol κ ε (m A)
    let res := evaluate A (initial A τ Q κ)
    res.1 = Fast.run A τ Q κ ∧
    Ratio.schemes A ε (ε*m A/2) res.1 ∧
    cost S P res ≤ bound (Fintype.card V) (Fast.factor κ a) ⌈2/ε⌉₊ 0 S P := by
  intro τ res
  obtain ⟨Q',eq,good⟩ := Arithmetic.extend hk hq
  have ht : 0 < τ := by unfold τ tol; positivity
  have h := Ratio.corollary17 vec hk good hn hz hm he hu pa hc hs pr
  refine ⟨evaluate_eq A τ Q κ,?_,?_⟩
  · unfold res
    rw [evaluate_eq,run_agree ha (tol_rat ha hr) ht eq]
    exact h.1
  · unfold res
    rw [initial_agree ha (tol_rat ha hr) ht eq]
    exact composition (evaluate_schedule A h.2 0) S P

/-- The same statement including optional self-loops. Both solves use only
rational oracle correctness. Search and per-slot costs are explicit inputs. -/
theorem loops_costed (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ) (bin : Loops.Binary A)
    (hr : ε ∈ R) (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 ≤ C) (ha : 0 < a)
    (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / ε^2 ≤ s)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A)) (S P : ℕ) :
    let res := evaluateLoops A Q κ ε
    res.1 = Loops.solve A Q κ ε ∧
    Ratio.schemes A ε (ε*m A/4) res.1 ∧
    cost S P res ≤ bound (Fintype.card V) (Fast.factor κ a) ⌈4/ε⌉₊
      (2^⌈128*(2*C)^2⌉₊) S P := by
  intro res
  obtain ⟨Q',eq,good⟩ := Arithmetic.extend hk hq
  refine ⟨evaluateLoops_eq A Q κ ε,?_,?_⟩
  · unfold res
    rw [loop_agree (binary_rat bin) hr he eq,evaluateLoops_eq]
    exact Loops.conclusions bin he hu good
  · unfold res
    rw [loop_agree (binary_rat bin) hr he eq]
    exact composition (loop_schedule
      (Loops.size_bound vec hk good bin he hu hc ha factorA hs pr)) S P

theorem explicit_bound (n c q d S P : ℕ) :
    DPTime.bound n c q d S P =
      2^(64*c*q^2*(1 + Nat.clog 2 c + 2 * Nat.clog 2 q)) +
      (S + (P*(2*n)*((2*(n+1)^2)^4 + d*(n+1)^2 + 3)^2)^2) := by
  unfold DPTime.bound Fast.exponent polynomial poly
  rw [show 16 * (4*(c*q^2)*(1 + Nat.clog 2 c + 2 * Nat.clog 2 q)) =
    64*c*q^2*(1 + Nat.clog 2 c + 2 * Nat.clog 2 q) by ring]

end GraphRegularity.DPTime
