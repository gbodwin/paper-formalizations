import TableRunBridge
open Finset
namespace GraphRegularity.TableRun
open GraphRegularity.Dynamic Algorithmic Algorithmic.Fast Algorithmic.Arithmetic Calibrated
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Executable controls. The first flag is true precisely for bisection. -/
def query (v : V) (xs : List V) (B : V × V → ℚ) (Z : Option (Data V))
    (balanced maximise : Bool) :=
  execute v xs B (fun k => if balanced then decide (k = Fintype.card V / 2) else true) maximise Z

/-- The Prop-valued solver is used only to state the common five guarantees. -/
noncomputable def asSolver (v : V) (xs : List V) (B : V × V → ℚ) (Z : Option (Data V)) :
    Ratio.Solver V := by
  classical
  exact fun ok b => (execute v xs B (fun k => decide (ok k)) b Z).1

omit [Nonempty V] in
theorem query_eq (v : V) (xs : List V) (B : V × V → ℚ) (Z : Option (Data V))
    (bisect maximise : Bool) :
    (query v xs B Z bisect maximise).1 =
      asSolver v xs B Z (if bisect then bis V else free) maximise := by
  classical
  unfold query asSolver
  cases bisect <;> simp [bis,free]

variable (v : V) (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ)
variable {B : V × V → ℚ} {A : Mat V} {ε C : ℝ} {Q : Mat V → Cut V} {κ s a : ℕ}
variable {Z : Option (Data V)}
include hn hu

theorem calibrated (ha : ∀ p, (B p:ℝ) = A p) (he : 0 < ε) (hm : 0 < m A)
    (hq : Oracle.Guarantee Q κ) (fit : Fits (initial A (tol κ ε (m A)) Q κ) Z)
    (ok : ℕ → Prop) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := asSolver v xs B Z ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*m A/2 := by
  classical
  have h := execute_correct v xs hn hu ha (by unfold tol; positivity) hq fit
    (fun k => decide (ok k)) b S (decide_eq_true hs)
  rw [show (4*(κ:ℝ)+1)*tol κ ε (m A) = ε*m A/2 by unfold tol; field_simp] at h
  exact ⟨of_decide_eq_true h.1,h.2⟩

theorem fast (ha : ∀ p, (B p:ℝ) = A p) (vec : ∀ M : Mat V, Quad.VectorEstimate M)
    (hk : 0 < κ) (hq : RationalGuarantee Q κ) (hr : ε ∈ R)
    (nn : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) (hm : 0 < m A)
    (he : 0 < ε) (le : ε ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) (pr : paper A s C)
    (fit : Fits (initial A (tol κ ε (m A)) Q κ) Z) :
    Ratio.schemes A ε (ε*m A/2) (asSolver v xs B Z) ∧
    ∀ i j, (query v xs B Z i j).2 ≤
      DPTime.bound (Fintype.card V) (Fast.factor κ a) ⌈2/ε⌉₊ 0 0 (each (Fintype.card V)) := by
  obtain ⟨Q',eq,good⟩ := Arithmetic.extend hk hq
  have rat : RatVec A := fun p => RingHom.mem_fieldRange.mpr ⟨B p,ha p⟩
  have hp : 0 < tol κ ε (m A) := by unfold tol; positivity
  rw [DPTime.initial_agree rat (DPTime.tol_rat rat hr) hp eq] at fit
  obtain ⟨T,ht,hg⟩ := Ratio.half A nn hz
  have h := Ratio.corollary17 vec hk good nn hz hm he le pa hc hs pr
  exact ⟨Ratio.bundle he le le_rfl (calibrated v xs hn hu ha he hm good fit) ht hg,
    fun _ _ => execute_bound v xs hn hu hp fit h.2 _ _⟩

end GraphRegularity.TableRun
