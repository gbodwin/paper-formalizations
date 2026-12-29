import UniqueShortestPaths.Directed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A finite triangular gluing. A chamber has three kinds of vertices.
Crossing wall i preserves all barycentric coordinates, and is permitted
only when the i-coordinate vanishes. Realize the quotient in a Hausdorff
product by recording continuous functions that distinguish its points. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}

abbrev Axis := Fin 3
def weights : Set (Axis → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}
abbrev Tri := ↥weights

theorem total (t : Tri) : ∑ i, t.val i = 1 := t.property.2
theorem nn (t : Tri) (i : Axis) : 0 ≤ t.val i := t.property.1 i
theorem bound (t : Tri) (i : Axis) : t.val i ≤ 1 :=
  (Finset.single_le_sum (f := t.val) (fun j _ => nn t j) (Finset.mem_univ i)).trans_eq (total t)
@[fun_prop] theorem coord_cont (i : Axis) : Continuous (fun t : Tri => t.val i) :=
  (continuous_apply i).comp continuous_subtype_val

instance triCompact : CompactSpace Tri := by
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Axis → ℝ)) (b := 1))
  · unfold weights
    rw [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_apply i)).inter (isClosed_eq (by fun_prop) continuous_const)
  exact fun t ht => ⟨ht.1,bound ⟨t,ht⟩⟩

instance triPreconnected : PreconnectedSpace Tri := by
  have h : Convex ℝ weights := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hx.2,hy.2,mul_one,hab]
  exact isPreconnected_iff_preconnectedSpace.mp h.isPreconnected

structure Scheme (F : Type*) where
  cross : Axis → Equiv.Perm F
  twice : ∀ i x, cross i (cross i x) = x
  sign : F → Bool
  flip : ∀ i x, sign (cross i x) = !(sign x)

namespace Scheme
variable (s : Scheme F)
def Step (A : Finset Axis) (x y : F) := ∃ i ∈ A, s.cross i x = y
abbrev Reach (A : Finset Axis) := Relation.EqvGen (s.Step A)
def zeroes (t : Tri) := Finset.univ.filter (fun i => t.val i = 0)

theorem mono {A B : Finset Axis} (h : A ⊆ B) {x y : F} (e : s.Reach A x y) :
    s.Reach B x y := by
  induction e with
  | rel a b h' =>
    obtain ⟨i,hi,he⟩ := h'
    exact .rel _ _ ⟨i,h hi,he⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

def mass (t : Tri) (A : Finset Axis) := ∏ i ∈ Aᶜ, t.val i

theorem mass_ne (t : Tri) (A : Finset Axis) :
    mass t A ≠ 0 ↔ zeroes t ⊆ A := by
  rw [mass,Finset.prod_ne_zero_iff]
  simp only [zeroes,Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
  exact ⟨fun h i hi => Classical.byContradiction fun hn => h i hn hi,fun h i hi he => hi (h he)⟩

abbrev Ambient (F : Type*) := Tri × (Finset Axis → F → ℝ)
def point (x : F) (t : Tri) : Ambient F :=
  (t,fun A y => if s.Reach A x y then mass t A else 0)

theorem identify (x y : F) (t u : Tri) :
    s.point x t = s.point y u ↔ t = u ∧ s.Reach (zeroes t) x y := by
  constructor
  · intro he
    have htu : t = u := congrArg Prod.fst he
    subst u
    refine ⟨rfl,?_⟩
    by_contra hn
    have h := congrArg (fun z : Ambient F => z.2 (zeroes t) y) he
    have hr : s.Reach (zeroes t) y y := .refl _
    exact (mass_ne t _).mpr Finset.Subset.rfl (by simpa [point,hn,hr] using h.symm)
  rintro ⟨rfl,h⟩
  refine Prod.ext rfl ?_
  funext A z
  by_cases hm : mass t A = 0
  · simp [point,hm]
  have h' := s.mono ((mass_ne t A).mp hm) h
  have heq : s.Reach A x z ↔ s.Reach A y z :=
    ⟨fun k => .trans _ _ _ (.symm _ _ h') k,fun k => .trans _ _ _ h' k⟩
  simp only [point,heq]

def carrier : Set (Ambient F) := ⋃ x, Set.range (s.point x)
abbrev Space := ↥s.carrier
def put (x : F) (t : Tri) : s.Space := ⟨s.point x t, Set.mem_iUnion.mpr ⟨x,t,rfl⟩⟩
theorem cover (z : s.Space) : ∃ x t, s.put x t = z := by
  obtain ⟨x,t,h⟩ := Set.mem_iUnion.mp z.property
  exact ⟨x,t,Subtype.ext h⟩
theorem put_eq (x y : F) (t u : Tri) :
    s.put x t = s.put y u ↔ t = u ∧ s.Reach (zeroes t) x y :=
  Subtype.ext_iff.trans (s.identify x y t u)

theorem seam (i : Axis) (x : F) (t : Tri) (h : t.val i = 0) :
    s.put x t = s.put (s.cross i x) t :=
  (s.put_eq _ _ _ _).mpr ⟨rfl,.rel _ _ ⟨i,by simp [zeroes,h],rfl⟩⟩

@[fun_prop] theorem point_cont (x : F) : Continuous (s.point x) := by
  apply continuous_id.prodMk
  apply continuous_pi
  intro A
  apply continuous_pi
  intro y
  by_cases h : s.Reach A x y
  · simp only [ite_eq_left h,mass]
    exact continuous_finsetProd _ fun i _ => coord_cont i
  simp only [ite_eq_right h]
  exact continuous_const

@[fun_prop] theorem put_cont (x : F) : Continuous (s.put x) :=
  (s.point_cont x).subtype_mk _

instance compact [Finite F] : CompactSpace s.Space :=
  isCompact_iff_compactSpace.mp (isCompact_iUnion fun x => isCompact_range (s.point_cont x))

end Scheme
end UniqueShortestPaths.Surface
