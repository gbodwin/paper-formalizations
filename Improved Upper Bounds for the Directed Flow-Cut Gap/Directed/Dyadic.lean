import Directed.PortCost

namespace Directed.Edge
open Finset
variable {V E K : Type} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
theorem dyadic (x : K) (k : ℕ) (h0 : 1 ≤ x) (h1 : x ≤ 2^(k+1)) :
    ∃ i : Fin (k+1), 2^i.val ≤ x ∧ x ≤ 2*2^i.val := by
  induction k with
  | zero => exact ⟨⟨0,by omega⟩,by simpa using h0,by simpa using h1⟩
  | succ k ih =>
    by_cases h : x ≤ 2^(k+1)
    · obtain ⟨i,hlo,hhi⟩ := ih h
      exact ⟨⟨i.val,by omega⟩,hlo,hhi⟩
    · exact ⟨⟨k+1,by omega⟩,(lt_of_not_ge h).le,by rw [pow_succ _ (k+1),mul_comm] at h1; exact h1⟩

omit [Fintype V] [Fintype E] in
theorem round_ports (g : Graph V E) (k : ℕ) (w : E → K)
    (hw : ∀ e, 0 ≤ w e) (h1 : ∀ e, w e ≤ 1) :
    ∃ (p : Ports g (V × Fin (k+1))) (d : V ⊕ (V × Fin (k+1)) → K),
      (∀ j, 0 ≤ d j) ∧ (∀ e, 2*w e ≤ d (p.port e) + 2/2^k) ∧
      (∀ e, d (p.port e) ≤ 4 * w e) := by
  have hq : (1 : K) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hp : (0 : K) < 2^k := zero_lt_one.trans_le hq
  have ht (e : E) : 1 ≤ 2^k*w e + 1 ∧ 2^k*w e + 1 ≤ 2^(k+1) := by
    constructor
    · exact le_add_of_nonneg_left (mul_nonneg hp.le (hw e))
    · rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left (h1 e) hp.le]
  choose i hi using fun e => dyadic _ k (ht e).1 (ht e).2
  let p : Ports g (V × Fin (k+1)) := ⟨fun e => (g.src e,i e),Prod.fst,fun _ => rfl⟩
  let d : V ⊕ (V × Fin (k+1)) → K := Sum.elim (fun _ => 0)
    (fun z => 4*(2^z.2.val-1)/2^k)
  refine ⟨p,d,?_,?_,?_⟩
  · rintro (v|⟨v,j⟩)
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:K) ≤ 2)))) hp.le
  · intro e
    change 2 * w e ≤ 4 * (2^(i e).val-1)/2^k + 2/2^k
    rw [← add_div,le_div_iff₀ hp]
    linarith [(hi e).2]
  · intro e
    change 4 * (2^(i e).val-1)/2^k ≤ 4*w e
    rw [div_le_iff₀ hp]
    linarith [(hi e).1]

variable {g : Graph V E} {w c : E → K} {a b : V} {A : K}

omit [Fintype E] in
theorem cap (hw : ∀ e, 0 ≤ w e) (h : Far g w a b) :
    Far g (fun e => min (w e) 1) a b := by
  intro S hs
  by_cases e : ∃ x ∈ S, 1 ≤ w x
  · obtain ⟨x, hx, hx'⟩ := e
    exact (le_min hx' le_rfl).trans (single_le_sum
      (f := fun y => min (w y) 1) (fun y _ => le_min (hw y) zero_le_one) hx)
  · push Not at e
    simpa only [sum_congr rfl (fun x hx => min_eq_left (e x hx).le :
      ∀ x ∈ S, min (w x) 1 = w x)] using h S hs

def order (n k : ℕ) := n + n*(k+1)

/-- A finite Theorem 30. Choose any k with 2^k ≥ 2n. The transformed graph
has n(k+2) vertices. No simplicity hypothesis on the labelled edge set. -/
theorem to_vertex (g : Graph V E) (k : ℕ)
    (hk : 2 * Fintype.card V ≤ 2^k) (hc : ∀ e, 0 ≤ c e) (hw : ∀ e, 0 ≤ w e)
    (ha : 0 ≤ A)
    (solve : VertexBound (order (Fintype.card V) k) (4 * ∑ e, w e) A) :
    ∃ X : Finset E, Cuts g w X ∧ ∑ e ∈ X, c e ≤ bill c w * (4*A) := by
  classical
  let u := fun e => min (w e) 1
  have hu : ∀ e, 0 ≤ u e := fun e => le_min (hw e) zero_le_one
  have hw' : ∑ e, u e ≤ ∑ e, w e := sum_le_sum fun _ _ => min_le_left _ _
  obtain ⟨p,d,hd,hl,hh⟩ := round_ports g k u hu (fun e => min_le_right _ _)
  have hs : VertexBound (Fintype.card V + Fintype.card (V × Fin (k+1))) (4 * ∑ e, u e) A := by
    intro U i H c' w' hn hc' hw'' ht
    exact solve U H c' w' (by simpa [order] using hn) hc' hw''
      (ht.trans (mul_le_mul_of_nonneg_left hw' (by norm_num)))
  have hδ : (Fintype.card V : K) * (2/2^k) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast hk
  obtain ⟨X,hx,hb⟩ := p.reduce hc hδ (by positivity) hd hl hh ha hs
  exact ⟨X,fun _ _ hf => hx _ _ (cap hw hf),
    hb.trans (mul_le_mul_of_nonneg_right
      (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hc e)) (by positivity))⟩
end Directed.Edge
