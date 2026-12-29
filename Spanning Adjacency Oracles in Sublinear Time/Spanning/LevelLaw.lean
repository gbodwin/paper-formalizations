import Spanning.LevelRegular
import Spanning.Hyper
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Spanning.Levels
open Finset
variable {K A J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype A] [Fintype J] [DecidableEq J]

structure Law (K A : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype A] where
  mass : A → K
  positive : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law
variable (μ : Law K A)

def mean (f : A → K) := ∑ a, μ.mass a * f a

open Classical in
noncomputable def prob (P : A → Prop) := μ.mean (fun a => if P a then 1 else 0)

theorem const_mean (x : K) : μ.mean (fun _ => x) = x := by
  rw [mean,← sum_mul,μ.total,one_mul]

theorem compare {f g : A → K} (h : ∀ a, f a ≤ g a) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.positive a)

theorem prob_mono {P Q : A → Prop} (h : ∀ a, P a → Q a) : μ.prob P ≤ μ.prob Q := by
  classical
  unfold prob
  apply compare
  intro a
  by_cases p : P a
  · simp [p,h a p]
  · simp [p]
    split <;> simp

theorem prob_pos (P : A → Prop) : 0 ≤ μ.prob P := by
  classical
  unfold prob
  apply le_trans (μ.const_mean 0).symm.le
  apply compare
  intro a
  split <;> simp

theorem markov {P : A → Prop} {g : A → K} {r : K} (nonneg : ∀ a, 0 ≤ g a)
    (h : ∀ a, P a → r ≤ g a) : r * μ.prob P ≤ μ.mean g := by
  classical
  rw [prob,mean,mean,mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (μ.positive a)
  split
  next p => simpa using h a p
  next => simpa using nonneg a

def independent (ν : J → Law K A) : Law K (J → A) where
  mass f := ∏ j, (ν j).mass (f j)
  positive f := prod_nonneg fun j _ => (ν j).positive _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : J => A) (fun i a => (ν i).mass a)]
    simp [Law.total]

theorem factor (ν : J → Law K A) (f : J → A → K) :
    (independent ν).mean (fun a => ∏ i, f i (a i)) = ∏ i, (ν i).mean (f i) := by
  unfold mean
  rw [Fintype.prod_sum (κ := fun _ : J => A) (fun i a => (ν i).mass a * f i a)]
  exact sum_congr rfl fun a _ => (prod_mul_distrib ..).symm

end Law
end Spanning.Levels
