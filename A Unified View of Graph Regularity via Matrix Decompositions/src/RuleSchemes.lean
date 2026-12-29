import RuleLoops
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open GraphRegularity.Dynamic Algorithmic Algorithmic.Fast Algorithmic.Arithmetic Calibrated TableRun
variable {V : Type} [Fintype V] (rule : Rule V)
variable [DecidableEq V] [Nonempty V]
variable (v : V) (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ)
variable {B : V × V → ℚ} {A : Mat V} {ε C : ℝ} {Q : Mat V → Cut V} {κ s a : ℕ}
variable {Z : Option (Data V)}
include hn hu

theorem calibrated (ha : ∀ p, (B p:ℝ) = A p) (he : 0 < ε) (hm : 0 < m A)
    (hq : Oracle.Guarantee Q κ) (fit : Fits (initial rule A (tol κ ε (m A)) Q κ) Z)
    (ok : ℕ → Prop) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := asSolver v xs B Z ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*m A/2 := by
  classical
  have h := execute_correct rule v xs hn hu ha (by unfold tol; positivity) hq fit
    (fun k => decide (ok k)) b S (decide_eq_true hs)
  rw [show (4*(κ:ℝ)+1)*tol κ ε (m A) = ε*m A/2 by unfold tol; field_simp] at h
  exact ⟨of_decide_eq_true h.1,h.2⟩

theorem fast (ha : ∀ p, (B p:ℝ) = A p) (vec : ∀ M : Mat V, Quad.VectorEstimate M)
    (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (nn : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) (hm : 0 < m A)
    (he : 0 < ε) (le : ε ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) (pr : paper A s C)
    (fit : Fits (initial rule A (tol κ ε (m A)) Q κ) Z) :
    Ratio.schemes A ε (ε*m A/2) (asSolver v xs B Z) ∧
    ∀ i j, (query v xs B Z i j).2 ≤
      DPTime.bound (Fintype.card V) (Fast.factor κ a) ⌈2/ε⌉₊ 0 0 (each (Fintype.card V)) := by
  have hp : 0 < tol κ ε (m A) := by unfold tol; positivity
  obtain ⟨T,ht,hg⟩ := Ratio.half A nn hz
  have capA := cap rule vec hk hq hm he pa hc (Nat.le_ceil _) (enough he le hs)
    ((prefix_iff A s C).mp pr)
  exact ⟨Ratio.bundle he le le_rfl (calibrated rule v xs hn hu ha he hm hq fit) ht hg,
    fun _ _ => execute_bound rule v xs hn hu hp fit capA _ _⟩
theorem loopSchemes
    (ha : ∀ p, (B p:ℝ) = A p) (vec : ∀ M : Mat V, Quad.VectorEstimate M)
    (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (bin : Loops.Binary A) (he : 0 < ε) (le : ε ≤ 1) (hc : 0 ≤ C) (pa : 0 < a)
    (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / ε^2 ≤ s)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A))
    (fit : Loops.useDP A → Fits (initial rule A (tol κ (ε/2) (m A)) Q κ) Z) :
    Ratio.schemes A ε (ε*m (Loops.off A)/2) (loopSolver v xs B Z) ∧
    ∀ i j, (loopQuery v xs B Z i j).2 ≤
      loopLimit (Fintype.card V) (Fast.factor κ a) ⌈4/ε⌉₊ (2^⌈128*(2*C)^2⌉₊) := by
  have cap := size_bound rule vec hk hq bin he le hc pa factorA hs pr
  obtain ⟨T,ht,hg⟩ := Ratio.half (Loops.off A) bin.offnn (fun i => by simp [Loops.off])
  rw [Loops.same] at hg
  refine ⟨Ratio.bundle he le le_rfl ?_ ht hg,fun _ _ => loop_count rule ha v xs hn hu he fit cap _ _⟩
  intro ok b S hok
  have ans := loop_additive rule ha v xs hn hu bin hq he fit (fun k => decide (ok k)) b S
    (decide_eq_true hok)
  exact ⟨of_decide_eq_true ans.1,ans.2⟩

end GraphRegularity.Rule
