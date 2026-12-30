import Probes36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {R n h i j d : ℕ} {x y : V}

theorem spacing (hr : 100000 ≤ R) (lo : R^2 ≤ d) (hi : d ≤ 2*R^2) :
    ∃ h, 12*h*R ≤ 8*d ∧ 6*h+100 ≤ 5*R ∧ d+13*h < 3*h*h := by
  by_cases a : 10*d ≤ 13*R^2
  · let l := 2*R/3
    have u : 3*l ≤ 2*R := by unfold l;omega
    have v : 2*R ≤ 3*l+2 := by unfold l;omega
    refine ⟨l,?_,by omega,?_⟩
    · linarith only [Nat.mul_le_mul_right R u,lo]
    · nlinarith only [Nat.pow_le_pow_left v 2,a,u,Nat.mul_le_mul_right R hr,hr]
  let l := 82*R/100
  have u : 100*l ≤ 82*R := by unfold l;omega
  have v : 82*R ≤ 100*l+99 := by unfold l;omega
  refine ⟨l,?_,by omega,?_⟩
  · linarith only [Nat.mul_le_mul_right R u,a,Nat.zero_le (R^2)]
  · nlinarith only [Nat.pow_le_pow_left v 2,hi,u,Nat.mul_le_mul_right R hr,hr]

namespace Free
variable (T : Free G S 2 R)
include T
theorem tangent (hr : 100000 ≤ R) (w : Walk G.adj x y n) (hn : n ≤ R^2+2) :
    ∃ e, Near S x y (n+e) ∧ 2*R*e ≤ 16*n+3*R^2+48*R := by
  let b := Nat.sqrt (48*n)
  have a : b^2 ≤ 48*n := by rw [sq];exact Nat.sqrt_le _
  have u : 48*n ≤ (b+1)^2 := by rw [sq];exact (Nat.lt_succ_sqrt _).le
  have s : 6*R*b ≤ b^2+9*R^2 := by
    exact_mod_cast (show 6*(R:ℤ)*b ≤ (b:ℤ)^2+9*(R:ℤ)^2 by
      nlinarith [sq_nonneg ((b:ℤ)-3*R)])
  have v : b+1 ≤ 12*R := by
    by_contra! q
    nlinarith only [Nat.pow_le_pow_left (show 12*R ≤ b by omega) 2,a,hn,hr,
      Nat.mul_le_mul_right R hr]
  rcases T.square (by decide) hr w hn u v with t|⟨⟨_,e,_⟩,_⟩
  · exact ⟨_,t,by linarith only [s,a]⟩
  rw [T.top] at e
  contradiction

theorem cross (hr : 100000 ≤ R) (hh : 6*h+100 ≤ 5*R)
    {a b : ℕ} (l : Access S (T.centers 2) a x) (r : Access S (T.centers 2) b y)
    (w : Walk G.adj x y n) (hn : n ≤ R^2) (sum : a+b ≤ 3*h) :
    Near S x y (n+6*h) := by
  obtain ⟨u,g,p⟩ := l
  obtain ⟨v,f,q⟩ := r
  have cut : a+n+b ≤ (R+2*1+2)^2 := by nlinarith
  have m := ((p.lift T.sub).flip.trans (show Near G x y n from ⟨_,w,le_rfl⟩)).trans (q.lift T.sub)
  rcases T.bridge 2 (by decide) le_rfl u g v f _ cut m with z|⟨⟨_,e,_⟩,_⟩
  · exact ((p.trans z).trans q.flip).weaken (by simp [extra];omega)
  rw [T.top] at e
  contradiction
end Free
end Uniform36
