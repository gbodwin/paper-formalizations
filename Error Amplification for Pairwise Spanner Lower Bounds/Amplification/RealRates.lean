import Amplification.Corollaries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
/-- Two-sided count control permits arbitrary real exponents, including negative ones. -/
lemma rpow_interval {x X K : ℝ} (hx : 0 < x) (hK : 0 < K) (lo : x ≤ X) (hi : X ≤ K*x)
    (a : ℝ) : X^a ≤ max 1 (K^a) * x^a := by
  rcases le_total 0 a with h|h
  · exact (Real.rpow_le_rpow (hx.trans_le lo).le hi h).trans
      ((Real.mul_rpow hK.le hx.le).trans_le (mul_le_mul_of_nonneg_right (le_max_right ..)
        (Real.rpow_nonneg hx.le _)))
  · exact (Real.rpow_le_rpow_of_nonpos hx lo h).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left ..)
        (Real.rpow_nonneg hx.le _)))

def rate (a b : ℝ) (k q : ℕ) := (b+(k-1 : ℕ)*(1-a))/(q : ℝ)
def factor (a b L : ℝ) (k q K : ℕ) :=
  max 1 ((overhead k : ℝ)^a) * max 1 ((K : ℝ)^rate a b k q) * L * (2*32^k : ℕ)

lemma real_transfer {n t m N Q E k q K : ℕ} {a b L : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hq : 0 < q) (hK : 0 < K) (hk : 0 < k)
    (hL : 0 < L) (input : (n : ℝ)^a * (t : ℝ)^b ≤ L*m)
    (nlo : n*t^(k-1) ≤ N) (nhi : N ≤ overhead k*(n*t^(k-1)))
    (qlo : t^q ≤ Q) (qhi : Q ≤ K*t^q) (hh : m*t^(k-1) ≤ 2*32^k*E) :
    (N : ℝ)^a * (Q : ℝ)^(rate a b k q) ≤ factor a b L k q K * E := by
  have hC : 0 < overhead k := by unfold overhead; positivity
  have hn' := rpow_interval (x := (n : ℝ)*t^(k-1)) (X := N) (K := overhead k)
    (by positivity) (by positivity) (by exact_mod_cast nlo) (by exact_mod_cast nhi) a
  have hq' := rpow_interval (x := (t : ℝ)^q) (X := Q) (K := K)
    (by positivity) (by positivity) (by exact_mod_cast qlo) (by exact_mod_cast qhi) (rate a b k q)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have eq : ((n : ℝ)*t^(k-1))^a * ((t : ℝ)^q)^(rate a b k q) =
      (n : ℝ)^a * (t : ℝ)^b * (t : ℝ)^(k-1) := by
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul ht'.le,
      ← Real.rpow_natCast_mul ht'.le, mul_assoc,← Real.rpow_add ht',mul_assoc,
      ← Real.rpow_natCast (t : ℝ) (k-1),← Real.rpow_add ht']
    unfold rate
    rw [mul_div_cancel₀ _ hq0]
    congr 2
    ring
  have hlast : (m : ℝ)*t^(k-1) ≤ ((2*32^k : ℕ) : ℝ)*E := by exact_mod_cast hh
  have hh' : (n : ℝ)^a * (t : ℝ)^b * (t : ℝ)^(k-1) ≤ L*(((2*32^k : ℕ) : ℝ)*E) := by
    apply (mul_le_mul_of_nonneg_right input (by positivity : (0 : ℝ) ≤ (t : ℝ)^(k-1))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlast hL.le
  apply (mul_le_mul hn' hq' (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,eq]
  apply (mul_le_mul_of_nonneg_left hh' (by positivity :
    (0 : ℝ) ≤ max 1 ((overhead k : ℝ)^a) * max 1 ((K : ℝ)^rate a b k q))).trans
  exact le_of_eq (by unfold factor; ring)

variable {V : Type} [Fintype V]

theorem real_corollaries (G : SimpleGraph V) (S : Finset V) (hs : 0 < S.card)
    {k : ℕ} (hk : 0 < k) (a b L : ℝ) (hL : 0 < L)
    (input : ∀ M, Spans G M (S ×ˢ S) 0 →
      (Fintype.card V : ℝ)^a * (S.card : ℝ)^b ≤ L*M.edgeFinset.card) :
    ∃ (W : Type) (_inst : Fintype W) (F : SimpleGraph W) (P : Finset (W × W)),
      (∃ m, Conclusion (Fintype.card V) (S.card^2) S.card m k F P) ∧
      (∀ H, Spans F H P (2*k-1) →
        (Fintype.card W : ℝ)^a*(P.card : ℝ)^rate a b k (k+1) ≤
          factor a b L k (k+1) 7 * H.edgeFinset.card) ∧
      (∀ H, Spans F H (terminals P ×ˢ terminals P) (2*k-1) →
        (Fintype.card W : ℝ)^a*((terminals P).card : ℝ)^rate a b k k ≤
          factor a b L k k (2*10^k) * H.edgeFinset.card) := by
  obtain ⟨M,hm,_,out⟩ := amplification G (S ×ˢ S) hk
  rw [square,card_product,← sq] at out
  obtain ⟨W,inst,F,P,h⟩ := out
  have hn := hs.trans_le (card_le_univ _)
  have eq : S.card^(k+1) = S.card^2*S.card^(k-1) := by rw [← pow_add]; congr 1; omega
  refine ⟨W,inst,F,P,⟨_,h⟩,?_,?_⟩
  · intro H hH
    exact real_transfer hn hs (Nat.succ_pos _) (by decide) hk hL (input M hm) h.vertices
      h.vertices' (eq.trans_le h.pairs) (by rw [eq]; exact h.pairs') (h.hard H hH)
  · intro H hH
    exact real_transfer hn hs hk (by positivity) hk hL (input M hm) h.vertices h.vertices'
      h.endpoints h.endpoints' (h.hard H (to_subset F H P _ hH))

end
end Amplification
