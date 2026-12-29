import Weighted.Output

noncomputable section
namespace PolynomialVFT.Weighted
open SimpleGraph Finset VFTSpanners Ledger
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
/-- The same sorted list is used by Algorithms 1 and 2 and the deterministic
construction. Its charge is at most 13 m (1 + floor(log₂ n)). -/
theorem front (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    let s := sort (fun e d => decide (w d ≤ w e)) (depth (Fintype.card V)) G.edgeFinset.toList
    s.1 = greedyInput G w ∧ s.2 ≤ 13*G.edgeFinset.card*PolynomialVFT.depth V := by
  have hm : G.edgeFinset.toList.length ≤ Fintype.card V^2 := by simpa using edges G
  obtain ⟨he,hc⟩ := sort_ok (fun e d => decide (w d ≤ w e)) _ _ (enough hm)
  refine ⟨he,hc.trans ?_⟩
  rw [length_toList]
  unfold depth PolynomialVFT.depth
  nlinarith [Nat.zero_le (Nat.log 2 (Fintype.card V)*G.edgeFinset.card)]

def scaleUp (n k : ℕ) := n*2^(Nat.log 2 n / k + 1)

theorem rounding (n k : ℕ) (hk : 1 ≤ k) :
    n^(k+1) ≤ (scaleUp n k)^k ∧ (scaleUp n k)^k ≤ 2^k*n^(k+1) := by
  by_cases hn : n = 0
  · simp [hn,scaleUp,Nat.ne_of_gt hk]
  let b := Nat.log 2 n / k
  have ha : n ≤ 2^((b+1)*k) := by
    apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hk
  have hb : 2^(b*k) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_mul_le_self (Nat.log 2 n) k)).trans (Nat.pow_log_le_self 2 hn)
  unfold scaleUp
  rw [mul_pow,← pow_mul,pow_succ n]
  refine ⟨Nat.mul_le_mul_left _ ha,?_⟩
  rw [Nat.add_mul,one_mul,pow_add]
  exact (Nat.mul_le_mul_left (n^k) (Nat.mul_le_mul_right (2^k) hb)).trans_eq (by ring)

/-- ArXiv v3, p. 4, first additional property under the weighted hop rule.
The kth powers express the size and time scales without real rounding
or hidden logarithms. No upper limit on k, and no preordering hypothesis. -/
theorem sortedHop (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k : ℕ) (hk : 1 ≤ k) :
    let n := Fintype.card V
    let z := algorithm G w k
    z.1.Nodup ∧ (edgeGraph z.1.toFinset ≤ G) ∧
    Stretch G (edgeGraph z.1.toFinset) w (2*k-1) 0 ∧
    z.1.length^k ≤ 2^k*n^(k+1) ∧ z.2^k ≤ (452*k)^k*n^(2*k+1) := by
  let n := Fintype.card V
  obtain ⟨hl,hu⟩ := rounding n k hk
  obtain ⟨hd,_,ht,hc,hp⟩ := page4 G w hw hk hl
  refine ⟨hd,ht.1,ht,hc,(Nat.pow_le_pow_left hp k).trans ?_⟩
  rw [mul_pow]
  apply le_trans (Nat.mul_le_mul_left _ hu)
  rw [show 2*k+1 = k+(k+1) by omega,pow_add]
  simp only [mul_pow]
  rw [show 452 = 226*2 by decide,mul_pow]
  exact le_of_eq (by unfold n;ring)
end PolynomialVFT.Weighted
