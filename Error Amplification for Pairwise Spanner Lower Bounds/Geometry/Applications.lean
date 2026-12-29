import Geometry.Round
import Extension.Linear
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Geometry
noncomputable section
variable {k : ℕ}

theorem uniform (n s : ℕ) (hs : 2 ≤ s) (sn : s ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (T : Finset (Fin n)), T.card = s ∧
      ∀ H, Spans G H (T ×ˢ T) 0 →
        max ((n : ℝ)^(10/11 : ℝ)*(s : ℝ)^(4/11 : ℝ))
          ((n : ℝ)^(9/11 : ℝ)*(s : ℝ)^(6/11 : ℝ)) ≤ (loss : ℝ)*H.edgeFinset.card := by
  rcases le_total ((n : ℝ)^(10/11 : ℝ)*(s : ℝ)^(4/11 : ℝ))
    ((n : ℝ)^(9/11 : ℝ)*(s : ℝ)^(6/11 : ℝ)) with le|le
  · rw [max_eq_right le]; exact families.2 n s hs sn
  · rw [max_eq_left le]; exact families.1 n s hs sn

lemma pos : (0 : ℝ) < loss := by norm_num [loss]
def ce (N X k u : ℕ) := max
  ((N : ℝ)^(10/11 : ℝ)*(X : ℝ)^(((k : ℝ)+3)/(11*u)))
  ((N : ℝ)^(9/11 : ℝ)*(X : ℝ)^((2*(k : ℝ)+4)/(11*u)))

theorem pair_bounds (hk : 0 < k) (c : ℝ) (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*2^k ≤ N → 1 ≤ X → X ≤ N^2 →
      (X : ℝ) ≤ c*(N : ℝ)^(1+1/(k : ℝ)) →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P (2*k-1) → ce N X k (k+1) ≤ R*H.edgeFinset.card := by
  obtain ⟨A,ha,fa⟩ := real_range hk c hc le_rfl pos families.1
  obtain ⟨B,hb,fb⟩ := real_range hk c hc le_rfl pos families.2
  refine ⟨max A B,ha.trans_le (le_max_left ..),?_⟩
  intro N X hn hx xx cap
  unfold ce
  rw [← (rates hk (k+1)).1,← (rates hk (k+1)).2.1]
  by_cases le : (N : ℝ)^(10/11 : ℝ)*(X : ℝ)^rate (10/11) (4/11) k (k+1) ≤
      (N : ℝ)^(9/11 : ℝ)*(X : ℝ)^rate (9/11) (6/11) k (k+1)
  · obtain ⟨G,P,hp,lo⟩ := fb N X hn hx xx cap
    rw [max_eq_right le]
    exact ⟨G,P,hp,fun H h => (lo H h).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
  · obtain ⟨G,P,hp,lo⟩ := fa N X hn hx xx cap
    rw [max_eq_left (le_of_not_ge le)]
    exact ⟨G,P,hp,fun H h => (lo H h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))⟩

theorem subset_bounds (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*2^k ≤ N → 2 ≤ X → X ≤ N →
      ∃ (G : SimpleGraph (Fin N)) (T : Finset (Fin N)), T.card = X ∧
        ∀ H, Spans G H (T ×ˢ T) (2*k-1) → ce N X k k ≤ R*H.edgeFinset.card := by
  obtain ⟨A,ha,fa⟩ := Extension.subset hk le_rfl pos families.1
  obtain ⟨B,hb,fb⟩ := Extension.subset hk le_rfl pos families.2
  refine ⟨max A B,ha.trans_le (le_max_left ..),?_⟩
  intro N X hn hx xx
  unfold ce
  rw [← (rates hk k).1,← (rates hk k).2.1]
  by_cases le : (N : ℝ)^(10/11 : ℝ)*(X : ℝ)^rate (10/11) (4/11) k k ≤
      (N : ℝ)^(9/11 : ℝ)*(X : ℝ)^rate (9/11) (6/11) k k
  · obtain ⟨G,T,ht,lo⟩ := fb N X hn hx xx
    rw [max_eq_right le]
    exact ⟨G,T,ht,fun H h => (lo H h).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
  · obtain ⟨G,T,ht,lo⟩ := fa N X hn hx xx
    rw [max_eq_left (le_of_not_ge le)]
    exact ⟨G,T,ht,fun H h => (lo H h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))⟩

theorem barrier (hk : 0 < k) (B : ℝ) (hb : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ N X : ℕ, overhead k*2^k ≤ N → A < (N : ℝ)^2 →
      1 ≤ X → X ≤ N^2 → A*(N : ℝ)^(k+1) < (X : ℝ)^(k+3) →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P (2*k-1) → B*N < (H.edgeFinset.card : ℝ) :=
  linear_barrier hk le_rfl pos families.1 B hb
end
end Geometry
