import Spanning.LevelLaw

namespace Spanning.Levels
open Finset
variable {K A : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [DecidableEq A]

structure Bias (K : Type) [Field K] [LinearOrder K] where
  p : K
  pos : 0 < p
  small : p ≤ 1

namespace Bias
variable (b : Bias K)

def flip : Law K Bool where
  mass x := if x then b.p else 1-b.p
  positive x := by cases x; exact sub_nonneg.mpr b.small; exact b.pos.le
  total := by simp

def coins (A : Type) [Fintype A] [DecidableEq A] :=
  Law.independent (fun _ : A => b.flip)

theorem one_flip (x : K) :
    b.flip.mean (fun u => if u then x else 1) = 1+b.p*(x-1) := by
  simp [Law.mean,flip]
  ring

theorem moment (S : Finset A) (x : K) :
    (b.coins A).mean (fun f => x^(S.filter fun i => f i).card) =
      (1+b.p*(x-1))^S.card := by
  let g := fun i (u : Bool) => if i ∈ S then (if u then x else 1) else 1
  have a : (fun f : A → Bool => x^(S.filter fun i => f i).card) =
      fun f => ∏ i, g i (f i) := by
    funext f
    dsimp only [g]
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,← prod_filter,prod_const]
  rw [a,coins,Law.factor (fun _ : A => b.flip) g]
  have e : ∀ i : A, b.flip.mean (g i) = if i ∈ S then 1+b.p*(x-1) else 1 := by
    intro i
    by_cases q : i ∈ S
    · simpa only [g,q,ite_true] using b.one_flip x
    · simpa only [g,q,ite_false] using b.flip.const_mean 1
  simp only [e]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

end Bias
end Spanning.Levels
