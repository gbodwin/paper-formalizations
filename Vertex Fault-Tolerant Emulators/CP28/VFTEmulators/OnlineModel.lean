import VFTEmulators.Counters
import VFTEmulators.Decision
import Mathlib.Tactic.DeriveFintype

namespace VFTEmulators.Online
open Finset
open scoped ENNReal
noncomputable section

/-- A total order of labeled directed presentations of undirected input edges.
The order breaks ties. All input edges in this experiment have weight one. -/
structure Schedule (I V : Type) where
  ends : I → V × V
  time : I → ℕ

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {d : ℕ}

abbrev Coins (I V : Type) (d : ℕ) := (I × V × V) → Fin (d^2)

namespace Schedule
variable (L : Schedule I V)
def label (i : I) := s((L.ends i).1,(L.ends i).2)
def input := univ.image L.label

def WellFormed := Function.Injective L.time ∧ Function.Injective L.label ∧
  ∀ i, (L.ends i).1 ≠ (L.ends i).2

/-- Proposed insertion indicators and chosen forcing witnesses. -/
structure Trace (I V : Type) where
  takes : I → Prop
  fault : I → Finset V

variable (R : Trace I V)
open scoped Classical in
def past (i : I) := univ.filter fun j => R.takes j ∧ L.time j < L.time i

def sp (i : I) := (L.past R i).image L.label

/-- The exact post-insertion neighbor-pair trial in Algorithm 1. -/
def offered (i : I) (p : V × V) :=
  let J := insert (L.label i) (L.sp R i)
  p.1 ≠ p.2 ∧ p.1 ∉ R.fault i ∧ p.2 ∉ R.fault i ∧
    Adj J (L.ends i).1 p.1 ∧ Adj J (L.ends i).2 p.2

open scoped Classical in
def bonus (c : Coins I V d) (i : I) :=
  (univ.filter fun p : V × V => L.offered R i p ∧ (c (i,p)).val = 0).image
    (fun p => s(p.1,p.2))

def emulator (c : Coins I V d) (i : I) :=
  L.sp R i ∪ (L.past R i).biUnion (L.bonus R c)

/-- Both branches are checked against the prefix determined by all strictly earlier
insertions and all their actual coin outcomes. No future trials enter the test. -/
def Legal (c : Coins I V d) (f : ℕ) :=
  L.WellFormed ∧ ∀ i,
  (R.takes i → forces L.input (L.emulator R c i) unitW f 5 (L.ends i).1 (L.ends i).2 (R.fault i)) ∧
  (¬ R.takes i → covered L.input (L.emulator R c i) unitW f 5 (L.ends i).1 (L.ends i).2)

/- Ordered simple middle-heavy paths, oriented by the specified presentation of
their middle edge. The example always uses the same orientation at both middles. -/
open scoped Classical in
def psi (i : I) := univ.filter fun p : V × V =>
  p.1 ≠ p.2 ∧ p.1 ∉ R.fault i ∧ p.2 ∉ R.fault i ∧
    p.1 ≠ (L.ends i).2 ∧ p.2 ≠ (L.ends i).1 ∧
    Adj (L.sp R i) (L.ends i).1 p.1 ∧ Adj (L.sp R i) (L.ends i).2 p.2

def counter (i : I) (p : V × V) :=
  ((L.past R i).filter fun j => p ∈ L.psi R j).card

def mass (i : I) := ∑ p ∈ L.psi R i, L.counter R i p

open scoped Classical in
def Good (A : ℕ) := ∀ i, R.takes i → L.mass R i ≤ A

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem past_iff {i j : I} : j ∈ L.past R i ↔ R.takes j ∧ L.time j < L.time i := by
  classical
  simp [past]

omit [DecidableEq I] [Fintype V] in
theorem sp_iff {x y : V} {i : I} :
    s(x,y) ∈ L.sp R i ↔ ∃ j, R.takes j ∧ L.time j < L.time i ∧ L.label j = s(x,y) := by
  simp [sp,past_iff,and_assoc]

omit [DecidableEq I] [Fintype V] in
theorem sp_mono {i j : I} (lt : L.time j < L.time i) (tj : R.takes j) :
    insert (L.label j) (L.sp R j) ⊆ L.sp R i := by
  apply insert_subset
  · exact mem_image.mpr ⟨j,(L.past_iff R).mpr ⟨tj,lt⟩,rfl⟩
  apply image_mono
  ·
    intro b hb
    obtain ⟨t,l⟩ := (L.past_iff R).mp hb
    exact (L.past_iff R).mpr ⟨t,l.trans lt⟩

end Schedule
end
end VFTEmulators.Online
