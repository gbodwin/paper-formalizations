import Binary
namespace MLWAS.Continuous.Original.Flow
open Finset
open scoped Classical
noncomputable section

abbrev Pt := Fin 5
def lollipop : Graph Pt where
  E := {s(0,1),s(1,2),s(2,3),s(3,4),s(4,2)}
  w _ := 1
  W := 1
  pos := zero_le_one
  loopless x := by fin_cases x <;> decide
  bounds _ _ := ⟨zero_lt_one,le_rfl⟩

def arcs : Finset (Pt × Pt) := {(0,1),(2,3),(3,4),(4,2)}

theorem constraints : Arcs lollipop.E arcs 0 1 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Balance,outD,inD,arcs,Finset.sum_insert]
  · intro i
    fin_cases i <;> norm_num [outD,arcs,Finset.sum_insert]
  · simp [arcs,lollipop]

theorem budget : ∀ d, Walk lollipop lollipop.E 0 1 d →
    length lollipop arcs ≤ d + 3 * lollipop.W := by
  intro d w
  have one : (1:ℝ) ≤ d := by
    generalize h : (0 : Pt) = a at w
    cases w with
    | nil => exact (show (0 : Pt) ≠ 1 by decide) h |>.elim
    | cons _ r => exact le_add_of_nonneg_right (nonneg Subset.rfl r)
  have e : length lollipop arcs = 4 := by norm_num [length,lollipop,arcs]
  rw [e,show lollipop.W = 1 by rfl]
  linarith

def support := arcs.image fun e => s(e.1,e.2)

theorem separate {x y : Pt} {d : ℝ} (w : Walk lollipop support x y d) :
    x.val < 2 → y.val < 2 := by
  induction w with
  | nil => exact id
  | @cons a b _ _ e _ ih =>
    intro h
    apply ih
    simp [support,arcs] at e
    rcases e with h|h|h|h <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | decide | contradiction

/-- Every input pair admits a certificate. The particular feasible variable
    choice for (0,1) includes a selected arc unreachable from its source. -/
theorem extra_cycle :
    (∀ x y, Model lollipop lollipop.E (3*lollipop.W) x y) ∧
    Arcs lollipop.E arcs 0 1 ∧
    (∀ d, Walk lollipop lollipop.E 0 1 d → length lollipop arcs ≤ d + 3*lollipop.W) ∧
    (2,3) ∈ arcs ∧ ¬ ∃ d, Walk lollipop support 0 2 d := by
  refine ⟨?_,constraints,budget,by simp [arcs],?_⟩
  · intro x y
    have pos : 0 ≤ 3*lollipop.W := by norm_num [lollipop]
    exact (pair_iff pos Subset.rfl).mpr fun _ w => ⟨_,w,le_add_of_nonneg_right pos⟩
  · rintro ⟨_,w⟩
    exact (show ¬ (2 : Pt).val < 2 by decide) (separate w (by decide))

end
end MLWAS.Continuous.Original.Flow
