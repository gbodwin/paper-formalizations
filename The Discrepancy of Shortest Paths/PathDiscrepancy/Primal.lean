import PathDiscrepancy.Shatter
import PathDiscrepancy.Keys
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Definitions 1.2 and 3.5. Exact binary entries for paths and
maximum over all size-s subsets of a finite column set. -/
namespace PathDiscrepancy.FiniteMatrix
open Finset
variable {V : Type*} [DecidableEq V]

theorem columns (p : List V) (x y : V) :
    incidence p.toFinset x = (if x ∈ p then 1 else 0) ∧
    incidence (pairs p).toFinset (x,y) = (if (x,y) ∈ pairs p then 1 else 0) ∧
    incidence (Edges.row p) s(x,y) = (if (x,y) ∈ pairs p ∨ (y,x) ∈ pairs p then 1 else 0) := by
  have eq : s(x,y) ∈ Edges.row p ↔ (x,y) ∈ pairs p ∨ (y,x) ∈ pairs p := by
    simpa [Edges.key,uses] using Edges.mem_row p (x,y)
  simp only [incidence,List.mem_toFinset,eq,and_self]

def traces (R : Finset (Finset V)) (A : Finset V) := (R.image (A ∩ ·)).card
def primal (S : Finset V) (R : Finset (Finset V)) (s : ℕ) :=
  (S.powersetCard s).sup (traces R)

theorem attained {s : ℕ} {S : Finset V} (R : Finset (Finset V)) (h : s ≤ S.card) :
    ∃ A ⊆ S, A.card = s ∧ traces R A = primal S R s := by
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq h
  obtain ⟨A,ha,top⟩ := exists_max_image (S.powersetCard s) (traces R)
    ⟨B,mem_powersetCard.mpr ⟨sub,sz⟩⟩
  exact ⟨A,(mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2,
    le_antisymm (le_sup ha) (Finset.sup_le top)⟩

theorem growth {rows : Finset (List V)} {seg : V → V → List V}
    (hc : consistent rows seg) (U : Finset V) (s : ℕ) :
    primal U (rows.image (traceSet U)) s ≤ s^2+1 := by
  apply Finset.sup_le
  intro A hA
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hA
  rw [traces,image_image,← sz]
  exact restrictedShatter hc _ _ sub

end PathDiscrepancy.FiniteMatrix
