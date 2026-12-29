import PartEndpoint
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace AN
open RefineRun
abbrev Pair (n : ℕ) := Cut (Fin n)
def axis (b : Bool) : ℝ := if b then 1 else -1
def form (M : Mat (Fin n)) (c : Pair n) :=
  ∑ p, M p * axis (c.1 p.1) * axis (c.2 p.2)
def one : Fin n → Bool := fun _ => true
def quadrant (c : Pair n) (a b : Bool) : Pair n :=
  (fun i => c.1 i == a,fun i => c.2 i == b)
theorem expand (M : Mat (Fin n)) (c : Pair n) :
    form M c = rect M (quadrant c true true) - rect M (quadrant c true false) -
      rect M (quadrant c false true) + rect M (quadrant c false false) := by
  unfold form rect
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold inside quadrant
  dsimp only
  by_cases h : c.1 p.1 = true <;> by_cases k : c.2 p.2 = true <;> simp_all [axis]
theorem relation (M : Mat (Fin n)) (c : Pair n) :
    4 * rect M c = form M (one,one) + form M (c.1,one) + form M (one,c.2) + form M c := by
  unfold form rect
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold inside
  dsimp only
  cases c.1 p.1 <;> cases c.2 p.2 <;> simp [one,axis]
  ring
theorem lower (M : Mat (Fin n)) (c : Pair n) {B : ℝ} (h : ∀ s, |form M s| ≤ B) :
    |rect M c| ≤ B := by
  have a := abs_le.mp (h (one,one))
  have b := abs_le.mp (h (c.1,one))
  have d := abs_le.mp (h (one,c.2))
  have e := abs_le.mp (h c)
  exact abs_le.mpr (by constructor <;> linarith only [relation M c,a,b,d,e])
end AN
end GraphRegularity.Gate.Trial.Partition
