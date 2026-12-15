import OnlineReachabilityPreservers.ElmAlternating

/-! Separate the two opposite slope coincidences from a vanishing sum of gaps. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Hazel
variable {K : Type*} [Field K] {r i j k l : K} {x y z w : K × K}

def Match (r : K) (x y z w : K × K) (i j k l : K) :=
  shift r x i j + shift r y j k + shift r z k l = shift r w i l

theorem coordinates (e : Match r x y z w i j k l) :
    Equations (j-i) (k-j) (l-k) (x.1-w.1) (y.1-w.1) (z.1-w.1) ∧
    Equations (j-i) (k-j) (l-k) (x.2-w.2) (y.2-w.2) (z.2-w.2) := by
  simp only [Match,shift,point,Prod.mk_sub_mk,Prod.mk_add_mk,Prod.mk.injEq] at e
  have coord {s t u v : K} (h : j*s-i*s+(k*t-j*t)+(l*u-k*u) = l*v-i*v)
      (g : j^2*s-i^2*s+(k^2*t-j^2*t)+(l^2*u-k^2*u) = l^2*v-i^2*v) :
      Equations (j-i) (k-j) (l-k) (s-v) (t-v) (u-v) :=
    centered (i := i) (j := j) (k := k) (l := l) (x := s) (y := t) (z := u) (w := v)
      (by linear_combination h) (by linear_combination g) (by abel) (by abel) (by abel)
  exact ⟨coord e.1 e.2.2.1,coord e.2.1 e.2.2.2.1⟩

theorem paired (e : Match r x y z w i j k l) (a : j-i ≠ 0) (c : l-k ≠ 0)
    (xw : x ≠ w) (zw : z ≠ w) : k-i = 0 ↔ l-j = 0 := by
  obtain ⟨u,v⟩ := coordinates e
  have left := cross u
  have right := cross v
  rw [show k-j+(l-k) = l-j by abel,show j-i+(k-j)=k-i by abel] at left right
  constructor
  · intro h
    by_contra ne
    rw [h,mul_zero,zero_mul] at left right
    exact zw (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp left).resolve_left (mul_ne_zero c ne)))
      (sub_eq_zero.mp ((mul_eq_zero.mp right).resolve_left (mul_ne_zero c ne))))
  intro h
  by_contra ne
  rw [h,mul_zero,zero_mul] at left right
  exact xw (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp left.symm).resolve_left (mul_ne_zero a ne)))
    (sub_eq_zero.mp ((mul_eq_zero.mp right.symm).resolve_left (mul_ne_zero a ne))))

end OnlineReachabilityPreservers.Elm
