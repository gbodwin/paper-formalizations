import TableRunLoops
open Finset
namespace GraphRegularity.TableRun
open Algorithmic Algorithmic.Fast Algorithmic.Arithmetic Calibrated
variable {V : Type} [Fintype V] [DecidableEq V]

def loopQuery (v : V) (xs : List V) (B : V × V → ℚ) (Z : Option (Data V))
    (bisect maximise : Bool) :=
  loops v xs B Z (fun k => if bisect then decide (k = Fintype.card V / 2) else true) maximise

open scoped Classical
noncomputable def loopSolver (v : V) (xs : List V) (B : V × V → ℚ) (Z : Option (Data V)) :
    Ratio.Solver V := fun ok b => (loops v xs B Z (fun k => decide (ok k)) b).1

theorem loopQuery_eq (v : V) (xs : List V) (B : V × V → ℚ) (Z : Option (Data V))
    (bisect maximise : Bool) :
    (loopQuery v xs B Z bisect maximise).1 =
      loopSolver v xs B Z (if bisect then bis V else free) maximise := by
  unfold loopQuery loopSolver
  cases bisect <;> simp [bis,free]

variable [Nonempty V] {B : V × V → ℚ} {A : Mat V}
variable {ε C : ℝ} {Q : Mat V → Cut V} {κ s a : ℕ} {Z : Option (Data V)}

theorem loopSchemes (v : V) (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ)
    (ha : ∀ p, (B p:ℝ) = A p) (vec : ∀ M : Mat V, Quad.VectorEstimate M)
    (hk : 0 < κ) (hq : RationalGuarantee Q κ) (hr : ε ∈ R)
    (bin : Loops.Binary A) (he : 0 < ε) (le : ε ≤ 1) (hc : 0 ≤ C) (pa : 0 < a)
    (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / ε^2 ≤ s)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A))
    (fit : Loops.useDP A → Fits (initial A (tol κ (ε/2) (m A)) Q κ) Z) :
    Ratio.schemes A ε (ε*m (Loops.off A)/2) (loopSolver v xs B Z) ∧
    ∀ i j, (loopQuery v xs B Z i j).2 ≤
      loopLimit (Fintype.card V) (Fast.factor κ a) ⌈4/ε⌉₊ (2^⌈128*(2*C)^2⌉₊) := by
  obtain ⟨Q',eq,good⟩ := Arithmetic.extend hk hq
  have rat : RatVec A := fun p => RingHom.mem_fieldRange.mpr ⟨B p,ha p⟩
  have same : Loops.useDP A → Fits (initial A (tol κ (ε/2) (m A)) Q' κ) Z := by
    intro h
    have hm := h.1
    have hp : 0 < tol κ (ε/2) (m A) := by unfold tol; positivity
    rw [← DPTime.initial_agree rat (DPTime.tol_rat rat (R.div_mem hr (by simp))) hp eq]
    exact fit h
  have cap := Loops.size_bound vec hk good bin he le hc pa factorA hs pr
  obtain ⟨T,ht,hg⟩ := Ratio.half (Loops.off A) bin.offnn (fun i => by simp [Loops.off])
  rw [Loops.same] at hg
  refine ⟨Ratio.bundle he le le_rfl ?_ ht hg,fun _ _ => loop_count ha v xs hn hu he same cap _ _⟩
  intro ok b S hok
  have ans := loop_additive ha v xs hn hu bin good he same (fun k => decide (ok k)) b S
    (decide_eq_true hok)
  exact ⟨of_decide_eq_true ans.1,ans.2⟩
end GraphRegularity.TableRun
