import Extension.Tables
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section

lemma more {N X Y b c : ℕ} {L : ℝ} (G : SimpleGraph (Fin N))
    (P : Finset (Fin N × Fin N)) (hx : X ≤ N^2) (hP : P.card ≤ X)
    (hb : c ≤ b) (h : ∀ H, Spans G H P b → (Y : ℝ) ≤ L*H.edgeFinset.card) :
    ∃ Q : Finset (Fin N × Fin N), Q.card = X ∧
      ∀ H, Spans G H Q c → (Y : ℝ) ≤ L*H.edgeFinset.card := by
  obtain ⟨Q,hq,_,hQ⟩ := exists_subsuperset_card_eq (subset_univ P) hP (by simpa [sq] using hx)
  exact ⟨Q,hQ,fun H hh => h H ⟨hh.1,fun p hp =>
    (hh.2 p (hq hp)).trans (add_le_add_right (ENat.natCast_le_natCast.mpr hb) _)⟩⟩

/-- The piecewise unconditional lower bound, including the entire plateau. -/
theorem plateau {k b : ℕ} (hk : 0 < k) (hb : b ≤ 2*k-1) :
    ∃ L : ℝ, 0 < L ∧ ∀ N X : ℕ, overhead k*2^k ≤ N → 1 ≤ X → X ≤ N^2 →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P b →
          min ((X : ℝ)^k) ((N : ℝ)^(k+1)) ≤ L*(H.edgeFinset.card : ℝ)^k := by
  obtain ⟨R,hR,h⟩ := clique_pair hk (show 0 < 1 by decide)
  refine ⟨(2*R)^k,by positivity,?_⟩
  intro N X hn hx hx'
  have pos : 0 < N := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hx'; omega
  obtain ⟨t,ht,lo,hi⟩ := Threshold.choose_scale (by decide : 0 < 1) (by decide : 0 < 1)
    hk (show 1*1 ≤ N^(k+1) by rw [one_mul]; exact Nat.pow_pos pos)
  simp only [one_mul] at lo hi
  let Y := min X t
  have cap : Y^k ≤ 1*N^(k+1) := by
    rw [one_mul]; exact (Nat.pow_le_pow_left (min_le_right X t) k).trans lo
  obtain ⟨G,P,hp,hard⟩ := h N Y hn (le_min hx ht) ((min_le_left ..).trans hx') cap
  obtain ⟨Q,hq,hH⟩ := more G P hx' (hp.trans_le (min_le_left X t)) hb hard
  refine ⟨G,Q,hq,?_⟩
  intro H hs
  have up : min (X^k) (N^(k+1)) ≤ (2*Y)^k := by
    rw [mul_pow]
    rcases le_total X t with e|e
    · rw [show Y = X from min_eq_left e]
      exact (min_le_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
    · rw [show Y = t from min_eq_right e]
      exact (min_le_right ..).trans hi
  have up' : min ((X : ℝ)^k) ((N : ℝ)^(k+1)) ≤ (2*(Y : ℝ))^k := by exact_mod_cast up
  rw [← mul_pow,mul_assoc]
  exact up'.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hH H hs)
    (by norm_num)) k)

/-- Tight +2 pairwise scale at N = t⁸, |P| = t¹².
Every fixed multiple of the cited subset upper scale t¹¹ is beaten eventually. -/
theorem separation :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℕ, overhead 2*2^2 ≤ t^8 → 0 < t →
      ∃ (G : SimpleGraph (Fin (t^8))) (P : Finset (Fin (t^8) × Fin (t^8))),
        P.card = (t^6)^2 ∧
        (∃ H, Spans G H P 2 ∧ H.edgeFinset.card^3 ≤ (10*t^12)^3) ∧
        ∀ H, Spans G H P 2 →
          (t : ℝ)^12 ≤ R*H.edgeFinset.card ∧
          ∀ C : ℝ, R*C < t → C*(t : ℝ)^11 < H.edgeFinset.card := by
  obtain ⟨R,hR,h⟩ := clique_pair (show 0 < 2 by decide) (show 0 < 1 by decide)
  refine ⟨R,hR,?_⟩
  intro t hn ht
  have hx : t^12 ≤ (t^8)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht (by decide)
  obtain ⟨G,P,hp,hard⟩ := h (t^8) (t^12) hn (Nat.pow_pos ht) hx
    (by rw [one_mul,← pow_mul,← pow_mul])
  obtain ⟨Q,hq,hl⟩ := more G P hx hp.le (show 2 ≤ 2*2-1 by decide) hard
  refine ⟨G,Q,by rw [hq,← pow_mul],?_,?_⟩
  · obtain ⟨H,hs,he⟩ := pairwise_two G Q
    rw [hq,Fintype.card_fin] at he
    exact ⟨H,hs,he.trans_eq (by ring)⟩
  intro H hs
  have lo := hl H hs
  rw [Nat.cast_pow] at lo
  refine ⟨lo,?_⟩
  intro C hc
  apply lt_of_mul_lt_mul_left _ hR.le
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right hc (by positivity : 0 < (t : ℝ)^11)).trans_le
    (by rw [← pow_succ']; exact lo)
end
end Extension
