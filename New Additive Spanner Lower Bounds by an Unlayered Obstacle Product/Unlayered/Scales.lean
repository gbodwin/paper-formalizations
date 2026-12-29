import Unlayered.Widths
import Unlayered.Functional
namespace Unlayered.Pairwise
open Grid InnerGrid Inner
open scoped Classical
noncomputable section

/-- Parameters for the arbitrary fixed error construction. -/
structure Param where
  c : ℕ
  large : 16 ≤ c
  even : 2 ∣ c
  t : ℕ
  pos : 0 < t
  multiple : (c^102).factorial ∣ t

namespace Param
variable (P : Param)
def r := P.c^102
def m := 1073741824 * P.c^2 * P.t
def L := P.c * P.m
def w := P.L * P.r + P.r/2
def h := 4*P.c^2*P.L + 2*P.c^2
theorem cp : 0 < P.c := by have := P.large; omega
theorem mp : 0 < P.m := by have := P.cp; have := P.pos; unfold m; positivity
theorem lp : 0 < P.L := Nat.mul_pos P.cp P.mp
theorem rp : 0 < P.r := Nat.pow_pos P.cp
theorem wp : 0 < P.w := by have := Nat.mul_pos P.lp P.rp; unfold w; omega
theorem hp : 0 < P.h := by have := P.cp; unfold h; positivity
theorem re : 2 ∣ P.r := dvd_pow P.even (by decide : 102 ≠ 0)
theorem he : 2 ∣ P.h := by exact ⟨2*P.c^2*P.L + P.c^2, by unfold h; ring⟩
theorem aspect : 4*P.w = P.h*P.c^100 := by
  have h₁ := Nat.mul_div_cancel' P.re
  unfold w h
  rw [mul_add,show 4*(P.r/2) = 2*P.r by omega]
  unfold r
  ring
theorem wide : 4*P.r ≤ P.w := by
  have h₁ : 4 ≤ P.L := by
    have := P.large
    have h₂ : P.c ≤ P.L := by simpa [L] using Nat.mul_le_mul_left P.c P.mp
    omega
  exact (Nat.mul_le_mul_right P.r h₁).trans (Nat.le_add_right ..)

theorem hi : Conditions P.w P.h P.r (W P.c) :=
  cond ((by decide : 2 ≤ 16).trans P.large) P.wide P.aspect.le

theorem divides : ∀ v ∈ W P.c, v.1 ∣ (P.w : ℤ) - (P.c : ℤ)^102/2 := by
  intro v hv
  have h₁ := (P.hi.shape _ hv).1
  have h₂ := (P.hi.shape _ hv).2.1
  have := P.rp
  have hd : v.1.toNat ∣ P.r.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hdiv : v.1 ∣ (P.t : ℤ) := by
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ v.1)] using
      Int.natCast_dvd_natCast.mpr (hd.trans P.multiple)
  have he : ((P.r : ℕ) : ℤ) = (P.c : ℤ)^102 := by simp [r]
  rw [← he,w,Nat.cast_add,Int.natCast_ediv,Nat.cast_ofNat,add_sub_cancel_right,
    L,m,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv _) _) _

abbrev Idx := Index P.w P.h P.r (W P.c)
def β := P.r/2*(P.h/2)
def J := 2*P.c*P.β
def A := 16*P.c*P.J^2

theorem bp : 0 < P.β := by
  have := P.re
  have := P.rp
  have := P.he
  have := P.hp
  exact Nat.mul_pos (by omega : 0 < P.r/2) (by omega : 0 < P.h/2)

theorem jp : 0 < P.J := by have := P.bp; have := P.cp; unfold J; positivity
theorem ap : 0 < P.A := by have := P.jp; have := P.cp; unfold A; positivity

theorem population : Fintype.card P.Idx = P.β*P.c := by
  rw [Grid.count P.hi,InnerGrid.card]
  rfl

theorem slots : (P.β*P.c)*P.m ≤ P.w*P.h := by
  calc
    _ ≤ (P.r*P.h*P.c)*P.m := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)))
    _ = P.L*P.r*P.h := by unfold L; ring
    _ ≤ _ := Nat.mul_le_mul_right P.h (Nat.le_add_right ..)

theorem displacement (a : P.Idx) :
    (len P.hi a : ℤ)*a.2.val.1 = (P.L : ℤ) * P.r := by
  have hx := equal_x P.hi P.divides a
  have hy := (spec P.hi a).choose_spec.1.1
  have hr : (P.r : ℤ) = (P.c : ℤ)^102 := by simp [r]
  have hw : (P.w : ℤ) = (P.L : ℤ)*P.r + (P.r : ℤ)/2 := by
    rw [w,Nat.cast_add,Nat.cast_mul,Int.natCast_ediv,Nat.cast_ofNat]
  rw [← hr] at hx
  change x (target P.hi a) - x a.1.val = (P.w : ℤ) - (P.r : ℤ)/2 at hx
  rw [hy,hw,add_sub_cancel_left,add_sub_cancel_right] at hx
  exact hx
end Param
end
end Unlayered.Pairwise
