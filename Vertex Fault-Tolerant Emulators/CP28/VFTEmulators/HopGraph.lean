import VFTEmulators.CheckpointTwentyTwo
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

inductive Pt | u | a | b | z | c | h | v deriving DecidableEq
open Pt
instance : Fintype Pt := ⟨{u,a,b,z,c,h,v},by intro x;cases x <;> decide⟩
abbrev E := Sym2 Pt
abbrev L := List E
abbrev Net := Graph Pt
def pre : List (Pt × Pt) := [(u,a),(a,b),(b,z),(z,c),(c,h),(h,v),(u,z),(z,v)]
def order : List (Pt × Pt) := pre ++ [(u,v),(b,c)]
def label (p : Pt × Pt) := s(p.1,p.2)
def initial := (pre.map label)
def G := (order.map label).toFinset
def H : Net := insert s(b,c) initial.toFinset
def fee (e : E) : ℕ := if e = s(b,c) then 10 else 1
def W (e : E) : ℝ≥0∞ := fee e
theorem simple : ∀ i j : Pt, s(i,j) ∈ G → i ≠ j := by decide
theorem unique : (order.map label).Nodup := by decide
theorem sorted : (order.map label).Pairwise (fun e g => W e ≤ W g) :=
  (show (order.map label).Pairwise (fun e g => fee e ≤ fee g) by decide).imp
    fun q => Nat.cast_le.mpr q
def chain : Pt → ℕ
 | u => 0 | a => 1 | b => 2 | c => 3 | h => 4 | v => 5 | z => 6
theorem consecutive : ∀ x y : Pt, x ≠ z → y ≠ z → s(x,y) ∈ H → chain y ≤ chain x + 1 := by decide
def base : Pt → ℕ
 | b => 5 | a => 4 | u => 3 | v => 2 | h => 1 | c | z => 0
def mixed : Pt → ℕ
 | u => 9 | a => 8 | b => 7 | c => 2 | h => 1 | v | z => 0
theorem baseBound : ∀ x y : Pt, x ≠ z → y ≠ z → s(x,y) ∈ G →
    base x ≤ fee s(x,y) + base y := by decide
theorem mixedBound : ∀ x y : Pt, x ≠ z → y ≠ z → s(x,y) ∈ H →
    mixed x ≤ 1 + mixed y ∨ (x = b ∧ y = c) := by decide

end
end VFTEmulators.FullHop
