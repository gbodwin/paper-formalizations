import Spanning.Lottery

namespace Spanning.Sampling.Lottery
open Finset
variable {A : Type} (a : Lottery A)

def avg (f : A → ℚ) := (∑ e ∈ a.edges, f e) / a.edges.card

def mix (x y p : ℚ) : ℚ := p*x + (1-p)*y

def value (f : A → ℚ) (i : ℕ) :=
  ∑ e ∈ a.edges, a.propose i e * mix (f e) (a.avg f) (a.keep e)

def mean (v : ℕ → ℚ) := ∑ i ∈ a.bins, a.w i * v i

theorem balance (f : A → ℚ) : a.mean (a.value f) = a.avg f := by
  obtain ⟨p,h⟩ := a.unif
  have q : ∑ i ∈ a.bins, a.w i * (a.avg f) = a.avg f := by
    rw [← sum_mul,a.wsum,one_mul]
  have eq : ∀ i ∈ a.bins, a.w i * a.value f i =
      a.w i * a.avg f +
        ∑ e ∈ a.edges, (a.w i * a.propose i e) * a.keep e * (f e-a.avg f) := by
    intro i hi
    have b : a.w i * a.avg f =
        ∑ e ∈ a.edges, a.w i * a.propose i e * a.avg f := by
      rw [← sum_mul,← mul_sum,a.distrib i hi,mul_one]
    rw [b,← sum_add_distrib,value,mul_sum]
    apply sum_congr rfl
    intro e _
    unfold mix
    ring
  unfold mean
  rw [sum_congr rfl eq,sum_add_distrib,q,sum_comm]
  have edge : ∀ e ∈ a.edges,
      ∑ i ∈ a.bins, a.w i * a.propose i e * a.keep e * (f e-a.avg f) =
      p / a.edges.card * f e -
        ((∑ i ∈ a.bins, a.w i * a.propose i e) * a.keep e) * a.avg f := by
    intro e he
    rw [← sum_mul,← sum_mul,mul_sub,(h e he).1]
  rw [sum_congr rfl edge,sum_sub_distrib,← mul_sum,← sum_mul]
  by_cases live : a.edges.Nonempty
  · obtain ⟨e,he⟩ := live
    rw [(h e he).2]
    unfold avg
    simp only [div_eq_mul_inv]
    ring
  · rw [not_nonempty_iff_eq_empty.mp live]
    simp

theorem mix_nonneg {x y p : ℚ} (lo : 1/2 ≤ p) (hi : p ≤ 1)
    (a : 0 ≤ x) (b : 0 ≤ y) : 0 ≤ mix x y p :=
  add_nonneg (mul_nonneg ((by norm_num : (0:ℚ) ≤ 1/2).trans lo) a)
    (mul_nonneg (sub_nonneg.mpr hi) b)

theorem value_nonneg {f : A → ℚ} (hf : ∀ e ∈ a.edges, 0 ≤ f e) {i : ℕ} (hi : i ∈ a.bins) :
    0 ≤ a.value f i := by
  have nn : 0 ≤ a.avg f := div_nonneg (sum_nonneg hf) (Nat.cast_nonneg _)
  exact sum_nonneg fun e he => mul_nonneg (a.nonneg i hi e he)
    (mix_nonneg (a.correction e he).1 (a.correction e he).2 (hf e he) nn)

end Spanning.Sampling.Lottery
