import UniqueShortestPaths.Frame
import UniqueShortestPaths.Fan

/-! The link of a barycentric vertex is a single cycle of sectors. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}
namespace Scheme
open Polar Equiv.Perm
variable (s : Scheme F) (a : Frame)

def around (i : Axis) := Finset.univ.erase i

theorem link {x y : F} (h : s.Reach (around (a 0)) x y) : (s.spin a).SameCycle x y := by
  induction h with
  | rel x y h =>
    obtain ⟨i,hi,rfl⟩ := h
    rcases s.sides a x i (Finset.mem_erase.mp hi).1 with rfl|rfl
    · exact sameCycle_symm_apply_right.mpr (.refl _ _)
    exact sameCycle_apply_right.mpr (.refl _ _)
  | refl => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem iterate_reach (x : F) (n : ℕ) :
    s.Reach (around (a 0)) x ((s.spin a)^[n] x) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [iterate_succ_apply']
    refine .trans _ _ _ ih (.rel _ _ ⟨s.order a _ 2,?_,rfl⟩)
    rw [around,Finset.mem_erase,← s.pivot a ((s.spin a)^[n] x)]
    simp only [pivot,Finset.mem_univ,and_true]
    exact fun h => absurd ((s.order a _).injective (h.trans (s.pivot a _).symm)) (by decide)

variable (x : F)
def degree := minimalPeriod (s.spin a) x
instance degree_pos [Finite F] : NeZero (s.degree a x) := by
  obtain ⟨n,hn,_,he⟩ := (SameCycle.refl (s.spin a) x).exists_pow_eq''
  rw [coe_pow] at he
  exact ⟨(IsPeriodicPt.minimalPeriod_pos hn (show IsPeriodicPt (s.spin a) n x from he)).ne'⟩

def chamber (k : Fin (s.degree a x)) := (s.spin a)^[k.val] x

theorem distinct : Injective (s.chamber a x) := fun i j h =>
  Fin.ext (iterate_injOn_Iio_minimalPeriod (f := s.spin a) (x := x) i.isLt j.isLt h)

variable [Finite F]

theorem next (k : Fin (s.degree a x)) :
    s.chamber a x (advance k) = s.spin a (s.chamber a x k) := by
  unfold chamber advance
  split
  · exact iterate_succ_apply' _ _ _
  next h =>
    rw [← iterate_succ_apply' (s.spin a) k.val x,show k.val.succ = s.degree a x by omega]
    exact iterate_minimalPeriod.symm

theorem enumerate {y : F} (h : s.Reach (around (a 0)) x y) :
    ∃ k, s.chamber a x k = y := by
  obtain ⟨n,he⟩ := (s.link a h).exists_nat_pow_eq
  rw [coe_pow] at he
  exact ⟨⟨n % s.degree a x,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩,
    iterate_mod_minimalPeriod_eq.trans he⟩

omit [Finite F] in
theorem apex (n : ℕ) (u : I) : s.sector a ((s.spin a)^[n] x) 0 u = s.sector a x 0 0 := by
  have e (y : F) (u v : I) : s.sector a y 0 u = s.sector a y 0 v := by
    unfold sector
    exact congrArg _ (Frame.ext (s.order a y) (by rw [Frame.at0,Frame.at0]) (by simp) (by simp))
  induction n generalizing u with
  | zero => exact e _ _ _
  | succ n ih =>
    rw [iterate_succ_apply',e _ u 0,← step,ih]

def fan : Fan (s.degree a x) s.Space where
  sector k := s.sector a (s.chamber a x k)
  cont k := (s.put_cont _).comp (Frame.tri_cont _)
  seam k r := by rw [next,step]
  center k l u v := (s.apex a x k.val u).trans (s.apex a x l.val v).symm

end Scheme
end UniqueShortestPaths.Surface
