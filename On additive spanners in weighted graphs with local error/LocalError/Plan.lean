import LocalError.Window
import LocalError.PlusTwo

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V}
  {H K : Finset (Sym2 V)} {d k : ℕ}

/-- Alternatives for one demand. Failure after paying both ends means
either the large neighborhood was missed or the two ends were not linked. -/
theorem plan (L : N.Light d H) (m k : ℕ) (z : V × V) :
    ∃ (F : Finset (Sym2 V)) (D A B : Finset V), N.Valid F ∧ F.card ≤ 2*m ∧
      ∀ K, H ⊆ K → F ⊆ K → ¬N.Good K z 4 →
       (d * (k+1) ≤ 6*D.card ∧ ∀ v ∈ D, ¬N.Rooted K v) ∨
       (d * (m+1) ≤ 12*A.card ∧ d * (m+1) ≤ 12*B.card ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬N.Bridges H K a b k) := by
  by_cases hz : Nonempty (N.G.Walk z.1 z.2)
  · obtain ⟨p,hp,hbest⟩ := best hz.some
    have hw := peak_bound p
    have good {J : Finset (Sym2 V)} (h : N.Route J z.1 z.2 (N.cost p + 4*N.peak p)) :
        N.Good J z 4 := by
      intro r hr
      exact h.weaken (add_le_add (hp r) (mul_le_mul_of_nonneg_left (hbest r hr) (by norm_num)))
    by_cases hs : missing H p ≤ 2*m
    · refine ⟨buy H p,∅,∅,∅,buy_valid _,(buy_card _).trans hs,?_⟩
      intro K hK hF h
      exact (h (good ⟨p,buy_uses _ hK hF,le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hw.1)⟩)).elim
    by_cases hl : k < missing H p
    · obtain ⟨D,hD,hd⟩ := lemma1 L p hp hw.2
      refine ⟨∅,D,∅,∅,by simp [Valid],by simp,?_⟩
      intro K _ _ h
      refine Or.inl ⟨(Nat.mul_le_mul_left d hl).trans hD,?_⟩
      intro v hv hr
      exact h (good (((hd v hv).hit hr).weaken (by linarith [hw.1])))
    obtain ⟨F,A,B,hF,hc,hA,hB,hb⟩ := window L p hp hw.2 m (by omega)
    refine ⟨F,∅,A,B,hF,hc,?_⟩
    intro K hK hf h
    refine Or.inr ⟨hA,hB,?_⟩
    intro a ha b ht hbr
    exact h (good (hb K hK hf a ha b ht (fun q hq => hbr q (hq.trans (le_of_not_gt hl)))))
  exact ⟨∅,∅,∅,∅,by simp [Valid],by simp,fun _ _ _ h =>
    (h (fun p => (hz ⟨p⟩).elim)).elim⟩

theorem chooseTrees (N : Network V) (R : Finset V) :
    ∃ T, N.Valid T ∧ T.card ≤ R.card * Fintype.card V ∧
      ∀ K, T ⊆ K → ∀ v ∈ R, N.Rooted K v := by
  choose B hv hn hr using N.tree
  refine ⟨R.biUnion B,validUnion _ hv,card_biUnion_le_card_mul _ _ _ (fun v _ => hn v),?_⟩
  exact fun _ h v hv s p => (hr v s p).mono ((inUnion _ hv).trans h)

theorem chooseBridges (N : Network V) (H : Finset (Sym2 V)) (k : ℕ) (A B : Finset V) :
    ∃ T, N.Valid T ∧ T.card ≤ A.card * B.card * k ∧
      ∀ K, H ⊆ K → T ⊆ K → ∀ a ∈ A, ∀ b ∈ B, N.Bridges H K a b k := by
  choose F hv hn hb using fun z : V × V => N.connector H k z.1 z.2
  let S := A ×ˢ B
  refine ⟨S.biUnion F,validUnion _ hv,?_,?_⟩
  · simpa [S] using card_biUnion_le_card_mul S F k (fun z _ => hn z)
  intro K hH hT a ha b hb' p hp
  have hz : (a,b) ∈ S := mem_product.mpr ⟨ha,hb'⟩
  exact (hb (a,b) p hp).mono (union_subset hH ((inUnion F hz).trans hT))

end LocalError.Network
