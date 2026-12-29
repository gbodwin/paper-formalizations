import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods

abbrev Vec (ι : Type) := ι → ℝ
def Box {ι : Type} : Set (Vec ι) := Icc 0 1

variable {ι : Type} [Fintype ι]

structure Economy (ι : Type) [Fintype ι] where
  u : Vec ι → Vec ι
  range : MapsTo u Box Box
  cont : ContinuousOn u Box
  ext : ∀ {x y}, x ∈ Box → y ∈ Box → x < y → ∀ i, x i = y i → u x i < u y i
  conc : ∀ i, ConcaveOn ℝ Box (fun x => u x i)

namespace Economy
variable (E : Economy ι) (a : Vec ι)
def Supported (C : Set ι) (x : Vec ι) := ∀ i, i ∉ C → x i = 0
def Blocks (C : Set ι) (x : Vec ι) :=
  C.Nonempty ∧ x ∈ Box ∧ Supported C x ∧ ∀ i ∈ C, E.u a i < E.u x i
def Core := ∀ C x, ¬ E.Blocks a C x
def IR := ∀ i x, ¬ E.Blocks a {i} x
def Pareto := ∀ x ∈ Box, ¬ E.u a < E.u x
def WeakPareto := ∀ x ∈ Box, ¬ ∀ i, E.u a i < E.u x i
def D := {x ∈ Box | E.u x ≤ E.u a}

variable {E a} {x y : Vec ι}

omit [Fintype ι] in
theorem zero_box : (0 : Vec ι) ∈ Box := ⟨le_rfl, zero_le_one⟩
theorem own_mono (E : Economy ι) (hx : x ∈ Box) (hy : y ∈ Box)
    (h : x ≤ y) (i : ι) (he : x i = y i) : E.u x i ≤ E.u y i := by
  rcases h.eq_or_lt with rfl | hl
  · exact le_rfl
  exact (E.ext hx hy hl i he).le

theorem Core.ir (h : E.Core a) : E.IR a := fun i => h {i}

theorem IR.zero (h : E.IR a) : 0 ∈ E.D a := by
  refine ⟨zero_box, fun i => le_of_not_gt fun hi => h i 0 ?_⟩
  exact ⟨singleton_nonempty _, zero_box, fun _ _ => rfl, by simpa using hi⟩

theorem Core.weak [Nonempty ι] (h : E.Core a) : E.WeakPareto a := by
  intro x hx hg
  exact h univ x ⟨univ_nonempty, hx, by simp [Supported], fun i _ => hg i⟩

theorem Pareto.weak [Nonempty ι] (h : E.Pareto a) : E.WeakPareto a := by
  intro x hx hg
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact h x hx ⟨fun j => (hg j).le, fun hh => (hg i).not_ge (hh i)⟩

theorem lemma10 (ha : a ∈ Box) (hp : E.WeakPareto a) {C : Set ι}
    (h : E.Blocks a C x) : x < a := by
  obtain ⟨⟨j,hj⟩, hx, hs, hu⟩ := h
  refine lt_of_le_of_ne ?_ (fun e => (hu j hj).ne (congrArg (fun z => E.u z j) e.symm))
  by_contra hle
  have hz : a ⊔ x ∈ Box := ⟨ha.1.trans le_sup_left, sup_le ha.2 hx.2⟩
  apply hp _ hz
  intro i
  by_cases hi : x i ≤ a i
  · exact E.ext ha hz (lt_of_le_not_ge le_sup_left (fun h => hle (le_sup_right.trans h)))
      i (by simp [hi])
  · have hic : i ∈ C := by
      by_contra hn
      exact hi ((hs i hn).le.trans (ha.1 i))
    exact (hu i hic).trans_le (E.own_mono hx hz le_sup_right i (by simp [le_of_not_ge hi]))

end Economy
end PublicGoods
