import Directed.LiftRows
namespace Directed.Potential
open Finset Poly
variable {V K : Type} [Fintype V] [LinearOrder V] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V)

def extend (x : V → K) : Col V → K :=
  combine x (Program.metric G (restore U x) a)

theorem project (B : K) (z : Col V → K) (h : Feasible G U a b B z) :
    Cover G U a b B (price z) := ((feasible ..).mp h).project

theorem lifted {B : K} {x : V → K} (h : Cover G U a b B x) :
    Feasible G U a b B (extend G U a x) := (feasible ..).mpr h.extend

def Paths (B : ℚ) (x : V → ℚ) :=
  LP.Primal (Maker.matrix (rowSet G U a b)) (Maker.rhs (rowSet G U a b) B) x

theorem paths_iff (B : ℚ) (x : V → ℚ) : Paths G U a b B x ↔ Cover G U a b B x := by
  rw [Paths,← Emit.primal_iff]
  simp only [Emit.primal,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨t,p⟩
    have n := fun i => (t i).1
    refine ⟨n,fun i => (t i).2,?_⟩
    intro S s
    by_cases m : S ⊆ U
    · have e : ∑ i ∈ S, restore U x i = ∑ i ∈ S, x i :=
        sum_congr rfl fun i h => ite_eq_left (m h)
      rw [e]
      obtain ⟨T,r,q⟩ := Rational.find_row (Maker.active G U a b)
        (mem_filter.mpr ⟨mem_univ S,m,s⟩)
      exact ((Emit.separated G U a b x n).mp p T r).trans
        (sum_le_sum_of_subset_of_nonneg q (fun i _ _ => n i))
    obtain ⟨i,hi,ni⟩ := not_subset.mp m
    have e : restore U x i = 1 := ite_eq_right ni
    exact e.symm.le.trans (single_le_sum (fun j _ => restored n j) hi)
  intro h
  refine ⟨fun i => ⟨h.lo i,h.cap i⟩,?_⟩
  cases e : Emit.separate G U a b x with
  | none => rfl
  | some S =>
    obtain ⟨m,s,lt⟩ := Emit.violated G U a b x h.lo e
    have eq : ∑ i ∈ S, restore U x i = ∑ i ∈ S, x i :=
      sum_congr rfl fun i hi => ite_eq_left (m hi)
    exact (lt.not_ge ((h.far _ s).trans_eq eq)).elim

theorem exact_projection (B : ℚ) (x : V → ℚ) :
    Paths G U a b B x ↔ ∃ z, Feasible G U a b B z ∧ price z = x := by
  rw [paths_iff]
  refine ⟨fun h => ⟨_,lifted G U a b h,rfl⟩,?_⟩
  rintro ⟨z,h,rfl⟩
  exact project G U a b B z h

omit [LinearOrder V] in
theorem cost_eq (z : Col V → ℚ) : dot cost z = dot Emit.objective (price z) := by
  rw [dot,objective]
  simp [dot,Emit.objective]
end Directed.Potential
