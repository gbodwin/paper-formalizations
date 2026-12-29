import Auxiliary.Demands
import Auxiliary.Family
set_option exponentiation.threshold 50000

namespace VeryFaulty.Unit.Appendix
open Finset
namespace Core
variable (A : Core)
noncomputable def input (p : 0 < A.d) : Input :=
  ⟨A.V,A.d,A.d,p,p,A.X ∘ (Fintype.equivFin A.I).symm,
    A.Y ∘ (Fintype.equivFin A.I).symm,A.E,A.L⟩

theorem asForced (p : 0 < A.d) (h : A.Exact) :
    Forced (A.input p).E (A.input p).X (A.input p).Y (A.input p).l := by
  refine ⟨h.2.1,fun i j => h.2.2.1 _ _,?_⟩
  intro e he
  obtain ⟨i,j,path,no⟩ := h.2.2.2 _ he
  let f := Fintype.equivFin A.I
  refine ⟨f i,f j,?_⟩
  simpa only [input,f,Function.comp_apply,Equiv.symm_apply_apply] using! And.intro path no

theorem asInner {g k : ℕ} (p : 0 < A.d) (h : A.Hard g k) :
    Inner (A.input p).E (A.input p).X (A.input p).Y (A.input p).l g k := by
  refine ⟨h.1,fun i j => h.2.1 _ _,?_⟩
  intro H sub small
  obtain ⟨i,j,path,far⟩ := h.2.2 _ sub small
  let f := Fintype.equivFin A.I
  refine ⟨f i,f j,?_⟩
  simpa only [input,f,Function.comp_apply,Equiv.symm_apply_apply] using And.intro path far
end Core

theorem supply34 (p : ℕ) (hp : 0 < p) :
    ∃ t, ∀ n ≥ t, Premise34 p 4 n := by
  obtain ⟨G,ok,cost⟩ := lemmaB3
  obtain ⟨N,hN⟩ := cost p hp
  refine ⟨N+1,fun n hn => ?_⟩
  obtain ⟨v,b,h,_⟩ := ok n
  obtain ⟨⟨lo,hi⟩,large⟩ := hN n (by omega)
  have pos : 0 < (G n).d := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no] at hi; simp at hi; omega
  have side := Nat.mul_le_mul_left 4 lo
  exact ⟨(G n).input pos,v,(G n).asForced pos ⟨b,h⟩,large,side,side⟩

theorem supply35 : ∃ t, ∀ n ≥ t, Premise35 20000 30735 4 n := by
  let u := 2^15364+3000000
  refine ⟨u^30734,fun n hn => ?_⟩
  obtain ⟨A,g,k,β,v,_,h,_,rate,lt,tol,sz,pos⟩ := Additive.build (u := u) le_rfl hn
  exact ⟨A.input pos,g,k,β,v,A.asInner pos h,lt,rate,tol,sz,sz⟩
end VeryFaulty.Unit.Appendix
