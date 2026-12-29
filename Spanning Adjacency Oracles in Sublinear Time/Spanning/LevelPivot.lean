import Spanning.LevelLaw

namespace Spanning.Levels.Law
open Finset
variable {K A J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [Fintype J] [DecidableEq J]

def exchange (i : J) : ((J → A) × A) ≃ ((J → A) × A) where
  toFun x := (Function.update x.1 i x.2,x.1 i)
  invFun x := (Function.update x.1 i x.2,x.1 i)
  left_inv x := by simp
  right_inv x := by simp

theorem balance (ν : J → Law K A) (i : J) (a : J → A) (x : A) :
    (independent ν).mass a * (ν i).mass x =
    (independent ν).mass (Function.update a i x) * (ν i).mass (a i) := by
  change (∏ j, (ν j).mass (a j)) * _ = (∏ j, (ν j).mass (Function.update a i x j)) * _
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
    (fun j => (ν j).mass (Function.update a i x j)) (mem_univ i),Function.update_self]
  have e : ∏ j ∈ univ.erase i, (ν j).mass (Function.update a i x j) =
      ∏ j ∈ univ.erase i, (ν j).mass (a j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e,mul_right_comm]

theorem resample (ν : J → Law K A) (i : J) (f : (J → A) → K) :
    (independent ν).mean f = (independent ν).mean
      (fun a => (ν i).mean fun x => f (Function.update a i x)) := by
  let g := fun q : (J → A) × A => (independent ν).mass q.1 * (ν i).mass q.2 * f q.1
  have e := (exchange (A := A) i).sum_comp g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  calc
    _ = ∑ a, ∑ x, g (a,x) := by
      unfold mean
      refine sum_congr rfl fun a _ => ?_
      simp only [g,← sum_mul,← mul_sum,(ν i).total,mul_one]
    _ = _ := by
      rw [← e]
      unfold mean
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [g,exchange,Equiv.coe_fn_mk,← balance,← mul_assoc]

open Classical in
theorem conditional (ν : J → Law K A) (i : J) (P : (J → A) → Prop) (r : K)
    (h : ∀ a, (ν i).prob (fun x => P (Function.update a i x)) ≤ r) :
    (independent ν).prob P ≤ r := by
  classical
  rw [prob,resample ν i]
  apply le_trans _ ((independent ν).const_mean r).le
  exact compare _ h

end Spanning.Levels.Law
