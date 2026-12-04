import Mathlib.Combinatorics.SimpleGraph.Dart
import OnlineReachabilityPreservers.DegreeTwoComponentModel

/-! Construct the admissible local phase counts in path and cycle coordinates. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- The local requirements for selecting a component's phases before
transporting the masks to the original graph. -/
structure CoordinatePhasePlan {n : ℕ} (H : SimpleGraph (Fin n)) (soft charged : Prop)
    [Decidable charged] where
  count : ℕ
  positive : 0 < count
  mask : Fin count → Finset (Fin n)
  port : soft → Fin count → H.Dart
  portInside : ∀ h a, (port h a).fst ∈ mask a
  five : soft → ∀ a, (mask a).card = 5
  passive : ¬soft →
    (3*count)*n+(4*count)*(if n=2 then 1 else 0) ≤
      5*(∑ a, (mask a).card)+count*(if charged then 1 else 0)
  edgeBound : ∀ {x y}, H.Adj x y → n ≠ 2 →
    7*((univ : Finset (Fin count)).filter (fun a => x ∈ mask a ∧ y ∈ mask a)).card ≤ 3*count
  conflict : ∀ a {x y z}, H.Adj x y → H.Adj x z → y ≠ z →
    x ∈ mask a → y ∈ mask a → z ∈ mask a →
    ∃ h : soft, (port h a).fst = x ∧ ((port h a).snd = y ∨ (port h a).snd = z)

/-- The three path residue masks keep twice the path size in total. -/
theorem pathResidueSelection_sum_card (n : ℕ) :
    (∑ a : Fin 3, (pathResidueSelection n a).card) = 2*n := by
  calc
    _ = ∑ a : Fin 3, ∑ x : Fin n, if x ∈ pathResidueSelection n a then 1 else 0 := by
      apply sum_congr rfl
      intro a _
      exact card_eq_sum_ite (subset_univ _)
    _ = ∑ x : Fin n, ∑ a : Fin 3, if x ∈ pathResidueSelection n a then 1 else 0 := sum_comm
    _ = ∑ _x : Fin n, 2 := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole, pathResidueSelection_vertex_count]
      rfl
    _ = _ := by simp [Nat.mul_comm]

/-- A path of at most two vertices can be kept in full. Longer paths
use the three residue masks. -/
def pathCoordinatePhasePlan {n : ℕ} (positive : 0 < n) :
    CoordinatePhasePlan (lineCoordinateGraph n) False False := by
  by_cases small : n ≤ 2
  · refine { count := 1
             positive := by decide
             mask := fun _ => univ
             port := False.elim
             portInside := fun h => h.elim
             five := fun h => h.elim
             passive := ?_
             edgeBound := ?_
             conflict := ?_ }
    · intro _
      simp only [Fintype.card_fin,card_univ,sum_const,nsmul_eq_mul,ite_false,mul_zero,add_zero]
      split <;> omega
    · intro x y edge neq
      have near : x.val+1=y.val ∨ y.val+1=x.val := edge
      have hx := x.isLt
      have hy := y.isLt
      omega
    · intro a x y z xy xz diff _ _ _
      have nearY : x.val+1=y.val ∨ y.val+1=x.val := xy
      have nearZ : x.val+1=z.val ∨ z.val+1=x.val := xz
      have hx := x.isLt
      have hy := y.isLt
      have hz := z.isLt
      have ne : y.val ≠ z.val := fun eq => diff (Fin.ext eq)
      omega
  · refine { count := 3
             positive := by decide
             mask := pathResidueSelection n
             port := False.elim
             portInside := fun h => h.elim
             five := fun h => h.elim
             passive := ?_
             edgeBound := ?_
             conflict := ?_ }
    · intro _
      have noPair : n ≠ 2 := by omega
      simp [noPair,pathResidueSelection_sum_card]
      omega
    · intro x y edge _
      rcases (show x.val+1=y.val ∨ y.val+1=x.val from edge) with forward | back
      · rw [pathResidueSelection_edge_count forward]
        decide
      · have hit : ((univ : Finset (Fin 3)).filter
            (fun a => x ∈ pathResidueSelection n a ∧ y ∈ pathResidueSelection n a)).card = 1 := by
          simpa only [and_comm] using pathResidueSelection_edge_count back
        rw [hit]
        decide
    · intro a x y z xy xz diff onX onY onZ
      exact (diff (pathResidueSelection_degreeOne a onX onY onZ (Or.inl xy) (Or.inl xz))).elim

/-- The ordinary rotated cycle mask pays its own three-fifths budget
except at length seven, where it uses the single deficit unit. -/
def cycleCoordinatePhasePlan {n : ℕ} (four : n+3 ≠ 4) :
    CoordinatePhasePlan (cycleGraph (n+3)) False (n+3=7) where
  count := n+3
  positive := by omega
  mask := cycleRotatedSelection (cycleDegreeOneTemplate n)
  port := False.elim
  portInside := fun h => h.elim
  five := fun h => h.elim
  passive := by
    intro _
    have notPair : n+3 ≠ 2 := by omega
    have cap : 3*(n+3) ≤ 5*(cycleDegreeOneTemplate n).card + (if n+3=7 then 1 else 0) := by
      by_cases seven : n+3=7
      · rw [cycleDegreeOneTemplate_card]
        simp [seven]
      · simpa [seven] using cycleDegreeOneTemplate_three_fifths four seven
    simp only [notPair,ite_false,mul_zero,add_zero,cycleRotatedSelection_card,sum_const,
      card_univ, Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    calc
      3*(n+3)*(n+3) = (n+3)*(3*(n+3)) := by ring
      _ ≤ (n+3)*(5*(cycleDegreeOneTemplate n).card + (if n+3=7 then 1 else 0)) :=
        Nat.mul_le_mul_left _ cap
      _ = _ := by ring
  edgeBound := by
    intro x y edge _
    have bound := cycleDegreeOneTemplate_edge_le_one_third edge
    omega
  conflict := by
    intro a x y z xy xz diff onX onY onZ
    exact (diff (cycleRotatedSelection_degreeOne (cycleDegreeOneTemplate_safe n) a
      onX onY onZ (Or.inl xy) (Or.inl xz))).elim

private def sevenCycleLocalPort (a : Fin 7) : (cycleGraph 7).Dart :=
  ⟨(sevenCycleSelectionPivot a,sevenCycleSelectionPivot a+1),
    cycleGraph_adj.mpr (Or.inr (by simp))⟩

private theorem sevenCycle_local_conflict :
    ∀ a x y z : Fin 7, (cycleGraph 7).Adj x y → (cycleGraph 7).Adj x z → y ≠ z →
    x ∈ sevenCycleSelection a → y ∈ sevenCycleSelection a → z ∈ sevenCycleSelection a →
    (sevenCycleLocalPort a).fst = x ∧ ((sevenCycleLocalPort a).snd = y ∨ (sevenCycleLocalPort a).snd = z) := by
  intro a x y z xy xz diff onX onY onZ
  have pivot := sevenCycleSelection_unique_pivot a x y z onX onY onZ xy xz diff
  have orient {w : Fin 7} (edge : (cycleGraph 7).Adj x w) : w = x+1 ∨ w = x-1 := by
    rcases cycleGraph_adj.mp edge with prev | next
    · right
      rw [sub_eq_iff_eq_add'] at prev
      rw [prev]
      simp
    · left
      rwa [sub_eq_iff_eq_add'] at next
  change sevenCycleSelectionPivot a = x ∧
    (sevenCycleSelectionPivot a+1 = y ∨ sevenCycleSelectionPivot a+1 = z)
  refine ⟨pivot.symm,?_⟩
  rw [← pivot]
  rcases orient xy with nextY | prevY
  · exact Or.inl nextY.symm
  rcases orient xz with nextZ | prevZ
  · exact Or.inr nextZ.symm
  · exact (diff (prevY.trans prevZ.symm)).elim

/-- On an uncharged seven-cycle the five-label mask has one designated
port incident to its unique possible conflict. -/
def softSevenCoordinatePhasePlan : CoordinatePhasePlan (cycleGraph 7) True False where
  count := 7
  positive := by decide
  mask := sevenCycleSelection
  port := fun _ => sevenCycleLocalPort
  portInside := fun _ a => sevenCycleSelection_pivot a
  five := fun _ => sevenCycleSelection_card
  passive := fun impossible => (impossible trivial).elim
  edgeBound := by
    intro x y edge _
    have eq : ((univ : Finset (Fin 7)).filter (fun a =>
        x ∈ sevenCycleSelection a ∧ y ∈ sevenCycleSelection a)).card = 3 := by
      rcases cycleGraph_adj.mp edge with forward | back
      · have dx : x=y+1 := by rwa [sub_eq_iff_eq_add'] at forward
        rw [dx]
        simpa only [and_comm] using sevenCycleSelection_edge_count y
      · have dy : y=x+1 := by rwa [sub_eq_iff_eq_add'] at back
        rw [dy]
        exact sevenCycleSelection_edge_count x
    rw [eq]
  conflict := by
    intro a x y z xy xz diff onX onY onZ
    exact ⟨True.intro,sevenCycle_local_conflict a x y z xy xz diff onX onY onZ⟩

end OnlineReachabilityPreservers
