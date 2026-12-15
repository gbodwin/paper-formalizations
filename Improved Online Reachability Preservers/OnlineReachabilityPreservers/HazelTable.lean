import OnlineReachabilityPreservers.HazelIdentity

/-! Two vector coordinates for the first and second layer powers, and a scalar form. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] {r i j k l : K} {x y z w : K × K}

abbrev Space (K : Type*) := K × K × K × K × K

def point (r : K) (x : K × K) (i : K) : Space K :=
  (i*x.1,i*x.2,i^2*x.1,i^2*x.2,i*norm r x)

def shift (r : K) (x : K × K) (i j : K) := point r x j - point r x i

theorem separate (ij : j-i ≠ 0) (e : shift r x i j = shift r w i j) : x = w := by
  simp only [shift,point,Prod.mk_sub_mk,Prod.mk.injEq] at e
  apply Prod.ext <;> apply mul_left_cancel₀ ij
  · linear_combination e.1
  linear_combination e.2.1

theorem displace (jl : l-j ≠ 0)
    (e : shift r x i j + shift r y j k + shift r z k l = shift r w i l) :
    (j-i)*(k-i)*((j-i)+(l-k))*(l-i)*norm r (x-w) = 0 := by
  let a := j-i
  let b := k-j
  let c := l-k
  have bc : b+c ≠ 0 := by unfold b c;rw [sub_add_sub_cancel'];exact jl
  have one : j = i+a := by unfold a;abel
  have two : k = j+b := by unfold b;abel
  have three : l = k+c := by unfold c;abel
  simp only [shift,point,Prod.mk_sub_mk,Prod.mk_add_mk,Prod.mk.injEq] at e
  have coord {x y z w : K} (u : j*x-i*x+(k*y-j*y)+(l*z-k*z) = l*w-i*w)
      (v : j^2*x-i^2*x+(k^2*y-j^2*y)+(l^2*z-k^2*z) = l^2*w-i^2*w) :=
    variance bc (x := x) (y := y) (z := z) (w := w)
      (by unfold a b c;linear_combination u) (by unfold a b c;linear_combination v)
      one two three
  have u := coord e.1 e.2.2.1
  have v := coord e.2.1 e.2.2.2.1
  have last : a*norm r x+b*norm r y+c*norm r z = (a+b+c)*norm r w := by
    unfold a b c
    linear_combination e.2.2.2.2
  rw [show k-i = a+b by unfold a b;abel,show l-i = a+b+c by unfold a b c;abel]
  change a*(a+b)*(a+c)*(a+b+c)*norm r (x-w) = 0
  simp only [norm,Prod.fst_sub,Prod.snd_sub] at last ⊢
  linear_combination b*c*(b+c)*last - u + r*v

end OnlineReachabilityPreservers.Hazel
