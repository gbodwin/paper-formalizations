import Spanning.LevelCoin

namespace Spanning.Levels.Law
open Finset
variable {K A J U : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]

def iid (μ : Law K A) (J : Type) [DecidableEq J] [Fintype J] :=
  independent (fun _ : J => μ)

def transpose : (J → U → A) ≃ (U → J → A) where
  toFun f u j := f j u
  invFun f j u := f u j
  left_inv _ := rfl
  right_inv _ := rfl

theorem swap_mean (μ : Law K A) (f : (J → U → A) → K) :
    ((μ.iid U).iid J).mean f =
      ((μ.iid J).iid U).mean (fun x => f (fun j u => x u j)) := by
  unfold mean
  apply Fintype.sum_equiv transpose
  intro x
  simp only [iid,independent,transpose,Equiv.coe_fn_mk]
  rw [prod_comm]

end Spanning.Levels.Law

namespace Spanning.Levels.Bias
open Finset
variable {K J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype J] [DecidableEq J] (b : Bias K)

def every (x : J → Bool) : K := if ∀ j, x j = true then 1 else 0

theorem survive_one : (b.coins J).mean (every (K := K)) = b.p^Fintype.card J := by
  let f := fun (_ : J) (u : Bool) => if u then (1:K) else 0
  have e : every (K := K) = fun x : J → Bool => ∏ i, f i (x i) := by
    funext x
    by_cases h : ∀ i, x i = true
    · simp [every,h,f]
    · rw [every,ite_eq_right h]
      push Not at h
      obtain ⟨i,t⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f,t])).symm
  have q (i : J) : b.flip.mean (f i) = b.p := by simp [Law.mean,flip,f]
  rw [e,coins,Law.factor (fun _ : J => b.flip) f]
  simp only [q,prod_const,card_univ]

theorem survive_two : (b.coins J).mean
    (fun x => if ∀ j, x j = true then (2:K) else 1) = 1+b.p^Fintype.card J := by
  conv_rhs => rw [← b.survive_one,← (b.coins J).const_mean 1]
  unfold Law.mean
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [every]
  split <;> ring

end Spanning.Levels.Bias
