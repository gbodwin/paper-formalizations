import Extension.Exact
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section

lemma cliqueFamily : Family 0 2 4 2 := by
  intro n s hs hsn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card (Fin n) by simpa)
  let S := univ.image f
  let G := (⊤ : SimpleGraph (Fin s)).map f
  refine ⟨G,S,by simp [S,card_image_of_injective _ f.injective],?_⟩
  intro M h
  have le : G ≤ M := by
    intro x y e
    obtain ⟨i,j,_,hi,hj⟩ := (map_adj ..).mp e
    subst x
    subst y
    have hp : (f i,f j) ∈ S ×ˢ S := mem_product.mpr
      ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
    have a : M.edist (f i) (f j) ≤ G.edist (f i) (f j) := by simpa using h.2 _ hp
    exact edist_eq_one_iff_adj.mp ((le_antisymm a (edist_anti h.1)).trans
      (edist_eq_one_iff_adj.mpr e))
  have lo := card_le_card (edgeFinset_mono le)
  unfold G at lo
  rw [Threshold.map_count] at lo
  have l : s.choose 2 ≤ M.edgeFinset.card := by
    have eq := card_edgeFinset_top_eq_card_choose_two (V := Fin s)
    rw [Fintype.card_fin] at eq
    apply eq.symm.trans_le
    convert lo using 1
    congr 1; ext; simp
  have h' : s^2 ≤ 4*s.choose 2 := by
    cases s with
    | zero => omega
    | succ s =>
      have a := Nat.add_one_mul_choose_eq s 1
      simp at a
      nlinarith
  rw [Real.rpow_zero,one_mul,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast h'.trans (Nat.mul_le_mul_left 4 l)

variable {k d C : ℕ} {a b L : ℝ}

theorem real_range (hk : 0 < k) (c : ℝ) (hc : 0 < c) (hd : 2 ≤ d) (hl : 0 < L)
    (family : Family a b L d) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*d^k ≤ N → 1 ≤ X → X ≤ N^2 →
      (X : ℝ) ≤ c*(N : ℝ)^(1+1/(k : ℝ)) →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P (2*k-1) →
          (N : ℝ)^a * (X : ℝ)^rate a b k (k+1) ≤ R*H.edgeFinset.card := by
  obtain ⟨D,hD⟩ := exists_nat_gt (c^k)
  have hd' : 0 < D := by exact_mod_cast (show (0 : ℝ) < D from (by positivity : 0 < c^k).trans hD)
  obtain ⟨R,hR,h⟩ := pairwise hk hd' hd hl family
  refine ⟨R,hR,?_⟩
  intro N X hn hx hx' cap
  apply h N X hn hx hx'
  have eq : (1+1/(k : ℝ))*(k : ℝ) = ((k+1 : ℕ) : ℝ) := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity),Nat.cast_add,Nat.cast_one]
  have bound := pow_le_pow_left₀ (by positivity) cap k
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ N),eq,Real.rpow_natCast] at bound
  exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right hD.le (by positivity))

/-- Numerator identities common to the two tables, with an arbitrary positive denominator index. -/
theorem rates (hk : 0 < k) (r : ℕ) :
    rate (10/11) (4/11) k r = ((k : ℝ)+3)/(11*r) ∧
    rate (9/11) (6/11) k r = (2*(k : ℝ)+4)/(11*r) ∧
    rate (2/3) (4/3) k r = ((k : ℝ)+3)/(3*r) ∧
    rate 0 2 k r = ((k : ℝ)+1)/r := by
  simp only [rate,Nat.cast_sub hk,Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem clique_pair (hk : 0 < k) (hc : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*2^k ≤ N → 1 ≤ X → X ≤ N^2 →
      X^k ≤ C*N^(k+1) →
      ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), P.card = X ∧
        ∀ H, Spans G H P (2*k-1) → (X : ℝ) ≤ R*H.edgeFinset.card := by
  have eq : rate 0 2 k (k+1) = 1 := by
    rw [(rates hk _).2.2.2,Nat.cast_add,Nat.cast_one,div_self (by positivity)]
  simpa only [eq,Real.rpow_zero,one_mul,Real.rpow_one] using
    pairwise hk hc le_rfl (by norm_num) cliqueFamily

theorem clique_subset (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ ∀ N X : ℕ, overhead k*2^k ≤ N → 2 ≤ X → X ≤ N →
      ∃ (G : SimpleGraph (Fin N)) (S : Finset (Fin N)), S.card = X ∧
        ∀ H, Spans G H (S ×ˢ S) (2*k-1) → (X : ℝ)^(1+1/(k : ℝ)) ≤ R*H.edgeFinset.card := by
  have eq : rate 0 2 k k = 1+1/(k : ℝ) := by
    rw [(rates hk _).2.2.2,add_div,div_self (by positivity)]
  simpa only [eq,Real.rpow_zero,one_mul] using
    subset hk le_rfl (by norm_num) cliqueFamily
end
end Extension
