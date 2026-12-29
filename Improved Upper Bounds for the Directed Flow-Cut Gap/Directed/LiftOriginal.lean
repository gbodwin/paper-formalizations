import Directed.LiftProject
namespace Directed.Potential
open Finset
variable {V K : Type} [Fintype V] [LinearOrder V] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : K)

structure Original (G : V → V → Prop) (U : Finset V) (a b : V) (B : K) (w : V → K) : Prop where
  lo : ∀ i, 0 ≤ w i
  cap : ∀ i ∈ U, w i ≤ 4*B
  out : ∀ i ∉ U, w i = 1
  far : Far G w a b

def restrict (w : V → K) (i : V) := if i ∈ U then w i else 0

theorem realize {z : Col V → K} (h : Feasible G U a b B z) :
    Original G U a b B (restore U (price z)) ∧
    ∑ i ∈ U, restore U (price z) i ≤ -(∑ j, cost j * z j) := by
  have q := project G U a b B z h
  refine ⟨⟨restored q.lo,fun i m => ?_,fun i m => ite_eq_right m,q.far⟩,?_⟩
  · simpa [restore,m] using q.cap i
  rw [objective,neg_neg,sum_congr rfl
    (show ∀ i ∈ U, restore U (price z) i = price z i from fun i m => ite_eq_left m)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => q.lo i)

theorem embed {w : V → K} (hb : 0 ≤ B) (h : Original G U a b B w) :
    let z := extend G U a (restrict U w)
    Feasible G U a b B z ∧ restore U (price z) = w ∧
      ∑ j, cost j * z j = -∑ i ∈ U, w i := by
  have eq : restore U (restrict U w) = w := by
    funext i
    by_cases hi : i ∈ U
    · simp [restore,restrict,hi]
    simp [restore,h.out i hi,hi]
  refine ⟨lifted G U a b ⟨?_,?_,by rw [eq]; exact h.far⟩,eq,?_⟩
  · intro i
    unfold restrict
    split
    · exact h.lo i
    exact le_rfl
  · intro i
    unfold restrict
    split
    · exact h.cap _ (by assumption)
    positivity
  rw [objective]
  change -(∑ i, restrict U w i) = _
  simp [restrict,sum_ite_mem]

theorem printed_projection (hb : 0 ≤ B) (w : V → K) :
    Original G U a b B w ↔ ∃ z, Feasible G U a b B z ∧ restore U (price z) = w ∧
      ∑ j, cost j*z j = -∑ i ∈ U, w i := by
  refine ⟨fun h => ⟨_,embed G U a b B hb h⟩,?_⟩
  rintro ⟨z,p,rfl,_⟩
  exact (realize G U a b B p).1

theorem printed_min {z : Col V → K} (hb : 0 ≤ B) (hz : Feasible G U a b B z)
    (opt : ∀ t, Feasible G U a b B t → ∑ j, cost j*t j ≤ ∑ j, cost j*z j) :
    let w := restore U (price z)
    Original G U a b B w ∧ ∑ j, cost j*z j = -∑ i ∈ U, w i ∧
    ∀ y, Original G U a b B y → ∑ i ∈ U, w i ≤ ∑ i ∈ U, y i := by
  intro w
  have p := realize G U a b B hz
  have le (y) (h : Original G U a b B y) : -∑ i ∈ U, y i ≤ ∑ j, cost j*z j := by
    obtain ⟨t,f,_,eq⟩ := (printed_projection G U a b B hb y).mp h
    exact eq.symm.le.trans (opt t f)
  have e : ∑ j, cost j*z j = -∑ i ∈ U, w i := le_antisymm (le_neg.mpr p.2) (le w p.1)
  exact ⟨p.1,e,fun y h => neg_le_neg_iff.mp ((le y h).trans_eq e)⟩
end Directed.Potential
