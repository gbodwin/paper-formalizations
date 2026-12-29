import Directed.Fan
namespace Directed.Witness
open Finset
variable {V I K : Type} [Fintype I] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h D r : ℕ}
    {R : V → V → Prop} [DecidableRel R] {ε M : K}
    {d : I → V → K} {q : I → Tile V h} {b : Fin h → V} {P : Fin h → Finset (Fin h)}

theorem all_charged (hg : ∀ i, Good R (d i) ε (q i)) (hp : ∀ k, (P k).card ≤ D)
    (hm : 0 ≤ M) (hs : Scarce R d q M) (r : ℕ) :
    (∑ i, ((univ.filter fun k => b k ∈ (q i).tails).card:K)) * (r*ε/2) ≤
      (∑ i, ((clean R b P (d i) (q i) ε r).card : K)) * (r*ε/2) +
      (h:K) * (D*(2*M)) := by
  let c (i : I) (k : Fin h) := if b k ∈ (q i).used then charge R b P (d i) k else (0:K)
  have hcost : ∑ i, ∑ k, c i k ≤ (h:K) * (D*(2*M)) := by
    rw [sum_comm]
    exact (sum_le_sum (s := univ) (fun k _ =>
      charge_bound (b := b) hm hs hp (b k) k)).trans_eq (by simp [nsmul_eq_mul])
  refine le_trans ?_ (add_le_add le_rfl hcost)
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold clean
  rw [← sum_boole,← sum_boole,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have h0 : 0 ≤ c i k := by unfold c; split; exact charge_nn _ _; exact le_rfl
  by_cases e : b k ∈ (q i).tails
  · have e' := (hg i).tail_mem e
    by_cases e1 : charge R b P (d i) k < r*ε/2
    · simp [e,e1,h0]
    · simpa [e,e1,c,e'] using le_of_not_gt e1
  · simp [e,h0]

variable [Fintype V]

/-- Quantitative combinatorial core of Lemma 17. The ratio r balances
the number of survivors with the value charged to midpoint pairs. -/
theorem congestion (ht : TransitiveOn R)
    (hg : ∀ i, Good R (d i) ε (q i)) (he : 0 < ε)
    (hm : 0 ≤ M) (hs : Scarce R d q M) (hh : 0 < h) (hd : h ≤ 2^D)
    (hr : 0 < r) (hrh : r ≤ h)
    (bal : (Fintype.card V:K) * (r:K)^2 ≤ 4 * (h:K)^3) :
    (Fintype.card I:K) * (h*r*ε) ≤ 12 * Fintype.card V * (D+1:K) * M := by
  have hh' : (0:K) < h := by exact_mod_cast hh
  have hr' : (0:K) < r := by exact_mod_cast hr
  let L := (D:K)+1
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨P,hp,hc⟩ := centers hd
  have upper (j : I) :
      ∑ i, ((univ.filter fun k => (q j).back k ∈ (q i).tails).card:K)
        ≤ 12*h*L*M/(r*ε) := by
    let b := (q j).back
    obtain ⟨root,ho⟩ := roots hh b R
    have hclean := all_clean (R := R) ht (hg j).order (hg j).back hc he hrh ho hg hp hm hs
    have hbad := all_charged (b := b) hg hp hm hs r
    rw [le_div_iff₀ (by positivity)]
    have ha := mul_le_mul_of_nonneg_right hclean hr'.le
    have hb := mul_le_mul_of_nonneg_right hbad (show (0:K) ≤ (h:K)^2 by positivity)
    have hbal := mul_le_mul_of_nonneg_right bal (show (0:K) ≤ L*M by positivity)
    apply le_of_mul_le_mul_right _ (show (0:K) < (h:K)^2 by positivity)
    simp only [Nat.cast_add,Nat.cast_one] at ha hb
    unfold L at hbal ⊢
    unfold b at hb
    linarith only [ha,hb,hbal]
  have bound := overlap q d hg _ (by positivity) upper
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at bound
  apply le_of_mul_le_mul_right _ hh'
  unfold L at bound
  linarith only [bound]
end Directed.Witness
