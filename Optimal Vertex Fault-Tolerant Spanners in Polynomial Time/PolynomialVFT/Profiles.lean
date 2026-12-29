import PolynomialVFT.Cost
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f : ℕ}

theorem mass_split {I : Type} (S : I → Finset V) [Fintype I] (U : Finset V) (L M : ℕ)
    (hi : co S U ≤ L) (ho : ∀ v ∉ U, co S (insert v U) ≤ M) :
    mass S U ≤ U.card*L + Fintype.card V*M := by
  have h (v : V) : co S (insert v U) ≤ (if v ∈ U then L else 0) + M := by
    split
    · rw [insert_eq_of_mem ‹_›]
      exact hi.trans (Nat.le_add_right _ _)
    · simpa using ho v ‹_›
  have hh := sum_le_sum (s := univ) fun v _ => h v
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const] at hh
  simpa [mass] using hh

theorem random_profile [NeZero f] {x : Batch V f (rounds V f)} (hn : f ≤ Fintype.card V)
    (hl : loads x) : Profile (sample ∘ x) f (98304*f*logs V) := by
  have h (S : Finset V) (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) :
      co (sample ∘ x) S ≤ 32768*f^(3-S.card)*logs V := hl _ h1 h3
  have hv (u : V) : co (sample ∘ x) {u} ≤ 32768*f^2*logs V := by
    simpa using h {u} (by simp) (by simp)
  constructor
  · intro u
    nlinarith only [hv u,Nat.zero_le (f^2*logs V)]
  · intro u
    apply le_trans (mass_split _ _ _ (32768*f*logs V) (hv u) ?_)
    · rw [card_singleton]
      nlinarith only [Nat.mul_le_mul_right (f*logs V) hn,Nat.zero_le (f^2*logs V)]
    · intro v hne
      have hh : (insert v {u} : Finset V).card = 2 := by rw [card_insert_of_notMem hne]; simp
      simpa [hh] using h (insert v {u}) (by omega) (by omega)
  · intro e he
    have hh := Sym2.card_toFinset_of_not_isDiag e he
    have he' : co (sample ∘ x) e.toFinset ≤ 32768*f*logs V := by
      simpa [hh] using h e.toFinset (by omega) (by omega)
    apply le_trans (Nat.mul_le_mul_left f (mass_split _ _ _ (32768*logs V) he' ?_))
    · rw [hh]
      nlinarith only [Nat.mul_le_mul_right (f*logs V) hn]
    · intro v hne
      have h3 : (insert v e.toFinset).card = 3 := by rw [card_insert_of_notMem hne,hh]
      simpa [h3] using h (insert v e.toFinset) (by omega) (by omega)

variable {I R : Type} [Fintype I] [Fintype R]

theorem bucket_vertex (h : I → V → R) (u : V) :
    co (bucketSets h) {u} ≤ Fintype.card I*(2*Fintype.card R) := by
  classical
  rw [co,count_prod]
  have h0 (i : I) :
      count (fun p : R × R => ({u} : Finset V) ⊆ bucketSets h (i,p)) ≤
        2*Fintype.card R := by
    rw [count_def]
    apply le_trans (card_le_card (t := ({h i u} ×ˢ univ) ∪ (univ ×ˢ {h i u})) ?_)
    · apply le_trans (card_union_le _ _)
      simp
      omega
    · rintro ⟨a,b⟩ ha
      have hh := (mem_filter.mp ha).2
      simp only [bucketSets,singleton_subset_iff] at hh
      split at hh
      · simpa [pair,eq_comm] using hh
      · simp at hh
  simpa using sum_le_sum (s := univ) fun i _ => h0 i

theorem hash_profile {h : I → V → R} {D : ℕ} (hf : 1 ≤ f)
    (hb : Balanced h f) (hc : Sparse h f) (hr : Fintype.card R ≤ 4*D*f) :
    Profile (bucketSets h) f ((200*D+40)*Fintype.card I) := by
  have hs (j) : f*(bucketSets h j).card ≤ 20*Fintype.card V := by
    rw [← uncap hb]
    unfold sets
    split
    · exact ‹_ ∧ _›.2
    · simp
  have hv (u : V) := (bucket_vertex h u).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr))
  constructor
  · intro u
    nlinarith only [hv u,Nat.zero_le (D*f*Fintype.card I),Nat.zero_le (f*Fintype.card I)]
  · intro u
    apply Nat.le_of_mul_le_mul_left _ hf
    apply le_trans (mass_size _ _ _ _ hs)
    nlinarith only [Nat.mul_le_mul_right (20*Fintype.card V) (hv u),
      Nat.zero_le (D*f*Fintype.card I*Fintype.card V),Nat.zero_le (f*Fintype.card I*Fintype.card V)]
  · refine Sym2.ind ?_
    intro u v he
    apply le_trans (mass_size _ _ _ _ hs)
    rw [← uncap hb]
    have hh : co (sets h f) s(u,v).toFinset ≤ (2+2*D)*Fintype.card I :=
      hits_upper hc hr u v (by simpa using he)
    nlinarith only [Nat.mul_le_mul_right (20*Fintype.card V) hh,
      Nat.zero_le (D*Fintype.card I*Fintype.card V)]
end PolynomialVFT
