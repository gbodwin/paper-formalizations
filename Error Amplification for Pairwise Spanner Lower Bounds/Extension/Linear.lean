import Extension.Tables
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section

lemma cancel_ce {N X k : ℕ} {D : ℝ} (hk : 0 < k) (hn : 0 < N)
    (h : (N : ℝ)^(10/11 : ℝ)*(X : ℝ)^rate (10/11) (4/11) k (k+1) ≤ D*N) :
    (X : ℝ)^(k+3) ≤ D^(11*(k+1))*(N : ℝ)^(k+1) := by
  have h₁ : (10/11 : ℝ)*((11*(k+1) : ℕ) : ℝ) = ((10*(k+1) : ℕ) : ℝ) := by
    push_cast; ring
  have h₂ : rate (10/11) (4/11) k (k+1)*((11*(k+1) : ℕ) : ℝ) = ((k+3 : ℕ) : ℝ) := by
    rw [(rates hk _).1,Nat.cast_mul,show ((11 : ℕ) : ℝ) = 11 by norm_num,
      div_mul_cancel₀ _ (by positivity)]
    push_cast; rfl
  have p := pow_le_pow_left₀ (by positivity) h (11*(k+1))
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ N),
    ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ X),h₁,h₂,Real.rpow_natCast,
    Real.rpow_natCast] at p
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (N : ℝ)^(10*(k+1)))
  exact p.trans_eq (by rw [mul_left_comm,← pow_add,show 10*(k+1)+(k+1) = 11*(k+1) by ring])

/-- The finite obstruction behind the omega statement on p. 844.
The bound applies even beyond the range in Corollary 1.1. -/
theorem linear_barrier {k d : ℕ} {L : ℝ} (hk : 0 < k) (hd : 2 ≤ d) (hl : 0 < L)
    (ce : Family (10/11) (4/11) L d) (B : ℝ) (hb : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ N X : ℕ, overhead k*d^k ≤ N → A < (N : ℝ)^2 →
      1 ≤ X → X ≤ N^2 → A*(N : ℝ)^(k+1) < (X : ℝ)^(k+3) →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P (2*k-1) → B*N < (H.edgeFinset.card : ℝ) := by
  obtain ⟨R,hR,h⟩ := pairwise hk (by decide : 0 < 1) hd hl ce
  let A := (R*B)^(11*(k+1))
  refine ⟨A,by unfold A; positivity,?_⟩
  intro N X hn hA hx hx' hlarge
  have pos : 0 < N := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hx'; omega
  let Y := min X N
  have hy : A*(N : ℝ)^(k+1) < (Y : ℝ)^(k+3) := by
    rcases le_total X N with hle|hle
    · simpa [Y,min_eq_left hle] using hlarge
    · unfold Y
      rw [min_eq_right hle,show k+3 = 2+(k+1) by omega,pow_add _ 2 (k+1)]
      exact mul_lt_mul_of_pos_right hA (by positivity)
  have hy' : Y^k ≤ 1*N^(k+1) := by
    rw [one_mul]
    exact (Nat.pow_le_pow_left (min_le_right X N) k).trans
      (Nat.pow_le_pow_right pos (by omega))
  obtain ⟨G,P,hp,hard⟩ := h N Y hn (le_min hx pos) ((min_le_left ..).trans hx') hy'
  obtain ⟨Q,hq,_,hQ⟩ := exists_subsuperset_card_eq (subset_univ P)
    (hp.trans_le (min_le_left X N)) (by simpa [sq] using hx')
  refine ⟨G,Q,hQ,?_⟩
  intro H hH
  have ph : Spans G H P (2*k-1) := ⟨hH.1,fun p h => hH.2 p (hq h)⟩
  by_contra! small
  apply hy.not_ge
  exact cancel_ce hk pos ((hard H ph).trans
    ((mul_le_mul_of_nonneg_left small hR.le).trans_eq (mul_assoc ..).symm))

/-- For any fixed additive allowance and linear budget the threshold must be Ω(N).
This follows from the repaired Proposition 1.1 without any BCE premise. -/
theorem long_barrier (r B : ℕ) :
    ∃ A : ℕ, 0 < A ∧ ∀ N D : ℕ, 0 < D → A*D < N →
      ∃ G : SimpleGraph (Fin N), ∀ H, Threshold.LongSpans G H D r →
        B*N < H.edgeFinset.card := by
  let k := r+1
  let C := (Threshold.constant k*2^k)^(k+1)
  refine ⟨C*B^k+1,by omega,?_⟩
  intro N D hd hn
  have hdn : D < N := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt hn
  obtain ⟨G,_,hard⟩ := Threshold.all_sizes (show 0 < k from Nat.succ_pos _) hd hdn
  refine ⟨G,?_⟩
  intro H hH
  have h : Threshold.LongSpans G H D (2*k-1) :=
    ⟨hH.1,fun x y e => (hH.2 x y e).trans (add_le_add_right
      (ENat.natCast_le_natCast.mpr (by unfold k; omega)) _)⟩
  by_contra! small
  have up := (hard H h).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D (Nat.pow_le_pow_left small k)))
  have eq : C*(D*(B*N)^k) = C*B^k*D*N^k := by rw [mul_pow]; ring
  have lt : C*B^k*D < N := (Nat.mul_le_mul_right D (Nat.le_succ _)).trans_lt hn
  apply (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (hd.trans hdn) (n := k))).not_ge
  rw [← eq,← pow_succ']
  exact up
end
end Extension
