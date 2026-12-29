import RoundPack
import RoundMatrix
import RoundFlags
import GateOptimization
open Finset
namespace GraphRegularity.Gate
variable {V : Type} [DecidableEq V]
def mark (S : Finset V) (i : V) := decide (i ∈ S)
def mask (l : List V) (S : Finset V) := l.map (mark S)
def width (n : ℕ) := n*n+1
def graphQ (g : V → V → Bool) (p : V × V) : ℚ := if g p.1 p.2 then 1 else 0

theorem countMask (l : List V) (S : Finset V) :
    (mask l S).count true = (l.map fun i => if i ∈ S then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [mask,List.map_cons,List.map_cons,List.sum_cons,← ih]
    by_cases h : v ∈ S <;> simp [mask,mark,h,add_comm]

variable [Fintype V] (l : List V) (hn : l.Nodup) (hu : l.toFinset = univ)
include hn hu
theorem cardinal (S : Finset V) : (mask l S).count true = S.card := by
  rw [countMask,← List.sum_toFinset _ hn,hu,← sum_filter]
  simp

theorem tallyPoints (g : V → V → Bool) (b : Bool) (S : Finset V) :
    Emit.value b (Edges.total (mark S) g l l) = points (graphQ g) b S := by
  have h : (Edges.total (mark S) g l l : ℚ) =
      ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S then graphQ g p else 0 := by
    rw [Edges.total,← List.sum_toFinset _ hn,hu,Nat.cast_sum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Edges.tally,← List.sum_toFinset _ hn,hu,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    by_cases x : i ∈ S <;> by_cases y : j ∈ S <;> cases z : g i j <;>
      simp [graphQ,Edges.hit,mark,x,y,z]
  unfold points DPTime.qScore Emit.value
  rw [h]

theorem fitsPoints (g : V → V → Bool) (b : Bool) (S : Finset V) :
    Machine.Fits (width l.length) (Machine.rep (points (graphQ g) b S)) := by
  rw [← tallyPoints l hn hu]
  have x := Edges.totalBound (mark S) g l l
  have y := Nat.lt_two_pow_self (n := width l.length)
  unfold width at *
  cases b <;> simp [Machine.Fits,Machine.rep,Emit.value] <;> omega
end GraphRegularity.Gate
