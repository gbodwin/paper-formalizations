import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import RestorableShortestPaths.Core

/-!
# Unit real weights, finite vertex types and the classical restoration lemma

The integer construction is scaled by the positive common denominator. This
preserves every comparison, including equality. Thus the real formulation
does not depend on an assumption about representing or sampling real numbers.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G : Graph V} {s t : V} {p q : Route V} {f : Nat}
  {base : ℤ} {δ : Arc V → ℤ} {r : Arc V → ℝ}

def Graph.ofSimpleGraph (H : SimpleGraph V) : Graph V :=
  ⟨H.Adj,fun h => h.symm,H.irrefl⟩

theorem finiteVertices [Fintype V] : FiniteVertices V :=
  ⟨Finset.univ.toList,fun v => Finset.mem_toList.mpr (Finset.mem_univ v)⟩

noncomputable def normalize (base : ℤ) (δ : Arc V → ℤ) (a : Arc V) : ℝ :=
  (δ a : ℝ) / (base : ℝ)

theorem normalize_arc (hb : 0 < base) (δ : Arc V → ℤ) (a : Arc V) :
    perturbed 1 (normalize base δ) a = ((perturbed base δ a : ℤ) : ℝ) / (base : ℝ) := by
  have hb' : (0 : ℝ) < base := Int.cast_pos.mpr hb
  unfold normalize perturbed
  rw [Int.cast_add,add_div,div_self hb'.ne']

theorem normalize_cost (hb : 0 < base) (δ : Arc V → ℤ) (p : Route V) :
    cost (perturbed 1 (normalize base δ)) p =
      ((cost (perturbed base δ) p : ℤ) : ℝ) / (base : ℝ) := by
  induction p with
  | nil => rw [cost_nil,cost_nil,Int.cast_zero,zero_div]
  | cons a p ih =>
    rw [cost_cons,cost_cons,ih,normalize_arc hb,Int.cast_add,add_div]

theorem normalize_comparison (hb : 0 < base) (δ : Arc V → ℤ) (p q : Route V) :
    cost (perturbed 1 (normalize base δ)) p ≤ cost (perturbed 1 (normalize base δ)) q ↔
      cost (perturbed base δ) p ≤ cost (perturbed base δ) q := by
  rw [normalize_cost hb,normalize_cost hb,div_le_div_iff_of_pos_right (Int.cast_pos.mpr hb),
    Int.cast_le]

theorem ATW.normalize (h : ATW G f base δ) (hb : 0 < base) :
    ATW G f (1 : ℝ) (RestorableShortestPaths.normalize base δ) := by
  constructor
  · intro x y hadj
    unfold RestorableShortestPaths.normalize
    rw [← add_div,← Int.cast_add,h.anti hadj,Int.cast_zero,zero_div]
  · intro F hv hf s t hr
    obtain ⟨p,hp⟩ := h.tie F hv hf s t hr
    exact ⟨p,hp.shortest,fun q hq => (normalize_comparison hb δ p q).mpr (hp.min q hq),
      fun q hq hle => hp.unique q hq ((normalize_comparison hb δ q p).mp hle)⟩

/-- Theorem 20 with the real-valued perturbation and the unit base of
Definition 18. A single perturbation works for all fault budgets. -/
theorem theorem20_real (G : Graph V) [Fintype V] :
    ∃ r : Arc V → ℝ, (∀ x y, G.adj x y → 0 < 1 + r (x,y)) ∧
      ∀ f, ATW G f 1 r := by
  obtain ⟨base,δ,hb,hpos,hall⟩ := theorem20 G finiteVertices
  refine ⟨normalize base δ,?_,fun f => (hall f).normalize hb⟩
  intro x y hadj
  change 0 < perturbed 1 (normalize base δ) (x,y)
  rw [normalize_arc hb]
  exact div_pos (Int.cast_pos.mpr (hpos hadj)) (Int.cast_pos.mpr hb)

/-- Theorem 19, specialized to real unit-base weights. -/
theorem theorem19_real {ρ : Family V} (ha : Antisymmetric G r)
    (h : SimpleGenerates G f (perturbed 1 r) ρ) :
    RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ Restorable G f ρ :=
  theorem19_simple ha zero_lt_one h

/-- Theorem 2 instantiated on a mathlib finite simple graph. -/
theorem theorem2_simpleGraph (H : SimpleGraph V) [Fintype V] :
    let G := Graph.ofSimpleGraph H
    ∃ π, Tiebreaking G π ∧ Consistent G π ∧
      ∀ e : Arc V, H.Adj e.1 e.2 → ∀ s t, Reach (G.delete e) s t →
        ∃ x, Reach G s x ∧ Reach G t x ∧
          Shortest (G.delete e) s t (π s x ++ rev (π t x)) :=
  theorem2 (Graph.ofSimpleGraph H) finiteVertices

/-- The classical unweighted restoration lemma (Theorem 1) for pairs
that remain joined after deletion, including the empty path for s = t. -/
theorem theorem1 (G : Graph V) [Fintype V] (s t : V) (e : Arc V)
    (he : G.adj e.1 e.2) (hr : Reach (G.delete e) s t) :
    ∃ x p q, Shortest G s x p ∧ Shortest G t x q ∧
      Shortest (G.delete e) s t (p ++ rev q) := by
  obtain ⟨π,hπ,_,hres⟩ := theorem2 G finiteVertices
  obtain ⟨x,hs,ht,hw⟩ := hres e he s t hr
  exact ⟨x,π s x,π t x,hπ.hit hs,hπ.hit ht,hw⟩

end RestorableShortestPaths
