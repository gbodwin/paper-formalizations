import Ledger.Hops

noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset Propagation VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V] {t k U : ℕ}

theorem unit_test (E : Labels V) (e : Sym2 V) :
    hop t E e ↔ miss (fun _ => 1) t E e univ := by
  simp [hop,Votes,Reach,miss,walkWeight]

theorem unit_distance (E : Labels V) (u v : V) :
    hop t E s(u,v) ↔ ENNReal.ofReal (t:ℝ) <
      faultDistance (edgeGraph E) (fun _ => 1) ∅ u v := by
  rw [unit_test,miss_iff _ (by simp)]
  simp

theorem hop_output (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) :
    Stretch G (output G w (hop (2*k-1))) w (2*k-1) 0 ∧
    (output G w (hop (2*k-1))).edgeFinset.card^k ≤ 2^k * Fintype.card V^(k+1) := by
  let T : Test V := hop (2*k-1)
  constructor
  · apply stretch_of_test _ _ _ _ _ (by omega) hw
    intro e he h
    obtain ⟨F,hF,_,hv⟩ := votes_of_failure (hw e)
      (fun _ hd => earlier (greedyInput_sorted G w) hd) h
    exact hv univ (subset_univ _) (by simp [card_eq_zero.mp (by omega : F.card = 0)])
  · rw [label_eq]
    have h : kept T (2*k-1) univ (greedyInput G w) = run T (greedyInput G w) :=
      filter_eq_self.mpr (fun e he => (greedy_step G w T (input_mem he)).2.mp he)
    have hh := kept_bound G w T k hk univ
    rw [h,card_univ] at hh
    exact hh

theorem meter {n m a : ℕ} (hk : 1 ≤ k) (hm : m ≤ n^2)
    (hu : n^(k+1) ≤ U^k) (ha : a^k ≤ 2^k*n^(k+1)) :
    (18*n+4)*(n*(2*k))+(14*n+4)*(2*(2*k-1))*a+m ≤ 189*k*n*U := by
  by_cases hn : n = 0
  · subst n
    have hh : a = 0 := by
      by_contra h
      have := pow_pos (by omega : 0 < a) k
      simp at ha
      omega
    simp [hh] at hm ⊢
    omega
  have hkn : n ≤ U := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by omega : k ≤ k+1)).trans hu)
  have hau : a ≤ 2*U := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    (by rw [mul_pow];exact ha.trans (Nat.mul_le_mul_left _ hu))
  have h1 : (18*n+4)*(n*(2*k)) ≤ 44*k*n*U := by
    nlinarith only [Nat.mul_le_mul_right (n*(2*k)) (by omega : 18*n+4 ≤ 22*n),
      Nat.mul_le_mul_left (44*k*n) hkn]
  have h2 : (14*n+4)*(2*(2*k-1))*a ≤ 144*k*n*U := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 14*n+4 ≤ 18*n)
      (by omega : 2*(2*k-1) ≤ 4*k)) hau
    nlinarith only [hh]
  nlinarith only [h1,h2,hm,Nat.mul_le_mul_left n hkn,Nat.mul_le_mul_right (n*U) hk]

/-- Preordered edges, one query per edge, with the propagation charges
from Rows. U can be the ceiling of n^(1+1/k). -/
theorem speed (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) (hu : Fintype.card V^(k+1) ≤ U^k) :
    let l := greedyInput G w
    let z := process (2*k-1) l
    let H := output G w (hop (2*k-1))
    Stretch G H w (2*k-1) 0 ∧ H.edgeFinset.card^k ≤ 2^k * Fintype.card V^(k+1) ∧
    z.paid + l.length ≤ 189*k*Fintype.card V*U := by
  obtain ⟨hs,hc⟩ := hop_output G w hw hk
  refine ⟨hs,hc,?_⟩
  have hn := (greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList
  have hh := (process_spec (2*k-1) (greedyInput G w) hn).2
  have he : (greedyInput G w).length = G.edgeFinset.card :=
    (greedyInput_perm G w).length_eq.trans G.edgeFinset.length_toList
  rw [label_eq] at hc
  have hp := meter hk (edges G) hu hc
  have hD : (sources V).card = Fintype.card V := by simp [sources]
  have hU : (nodes (univ : Finset V) (2*k-1)).card = Fintype.card V*(2*k) := by
    simp [nodes,show 2*k-1+1=2*k by omega]
  rw [hD,hU] at hh
  unfold charge at hh
  omega
end PolynomialVFT.Ledger
