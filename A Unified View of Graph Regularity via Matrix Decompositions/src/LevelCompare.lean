import LevelPair
namespace GraphRegularity.Gate.Level
open Machine
def Sized (w : ℕ) (l : List ℚ) := ∀ x ∈ l, Fits w (rep x)
namespace Pair
def time (w k : ℕ) := k+k+1+bound w k+(bound w k+1)+1
theorem run {w : ℕ} {l : List ℚ} (h : Sized w l)
    {i j : ℕ} {x y : ℚ} (hi : Addr.At l i x) (hj : Addr.At l j y) :
    let m := table w l
    Within step (time w l.length) (init m i j)
      (.done m i j (decide (x ≤ y)) (decide (i < j ∧ x = y))) := by
  intro m
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have hx := h _ (List.getElem_mem u)
  have hy := h _ (List.getElem_mem v)
  have p := fork m i j 0 0 false
  simp only [zero_add,Bool.false_or] at p
  have a := (Within.fromRun (runTable w l i j u v hx hy)).lift (g := step)
    (.first i j i j (decide (i < j))) (by intro a b e; simp only [step,e])
  have b := (Within.fromRun (runTable w l j i v u hy hx)).lift (g := step)
    (.second i j (decide (i < j)) (decide (l[i] ≤ l[j])))
    (by intro a b e; simp only [step,e])
  have g : decide (i < j ∧ l[i] = l[j]) =
      (decide (i < j) && decide (l[i] ≤ l[j]) && decide (l[j] ≤ l[i])) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc,← le_antisymm_iff]
  rw [g]
  exact (((p.mono (show i+j+1 ≤ l.length+l.length+1 by omega)).trans a).trans
    (.cons rfl b)).trans (.one rfl)
end Pair
end GraphRegularity.Gate.Level
