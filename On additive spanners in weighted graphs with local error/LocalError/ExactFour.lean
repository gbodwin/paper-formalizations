import LocalError.ExactTwo

namespace LocalError.Network
open Finset Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

theorem exactFour (N : Network V) (P : Finset (V × V)) (d b m k u : ℕ)
    (hn : 0 < Fintype.card V) (hu : 0 < u) (hu' : u ≤ m+1)
    (ht : Fintype.card V ≤ d * (d*(k+1))) (he : Fintype.card V ≤ 2*b * (d*u))
    (hcap : 2*(d*u) ≤ Fintype.card V*6)
    (hp : P.card*m ≤ Fintype.card V*d) (hk : b*b*k ≤ Fintype.card V*d) :
    ∃ (C : Finset (Fin (Fintype.card V))) (L : Finset (Fin (d*u))), ∃ K,
      C.card = min (6*d) (Fintype.card V) ∧ L.card = min 6 (d*u) ∧
      N.ConstantTrial P 4 (153*(Fintype.card V*d)) (pool V C ×ˢ pool V L) K := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose F D A B hv hf hsep h using dividedPlan hL m k
  obtain ⟨C,hC⟩ := clipped (Fintype.card V) (6*d)
  obtain ⟨L,hL'⟩ := clipped (d*u) 6
  let R := pool V C
  let S := pool V L
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hn.trans_le ht)
  have hdu := Nat.mul_pos hd hu
  have hr := live V C hn hn
  have hs := live V L hdu hn
  have hR (f) (h : f ∈ R) : (roots C f).card ≤ 6*d := by
    apply (rootBudget h).trans
    rw [Nat.mul_div_cancel_left _ hn]
    exact hC.le.trans (min_le_left _ _)
  have hS (f) (h : f ∈ S) : (roots L f).card ≤ 12*b := by
    apply (rootBudget h).trans
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul he (hL'.le.trans (min_le_left _ _))).trans
    exact le_of_eq (by ring)
  choose U hu hU hroot using N.chooseTrees
  choose J hj hJ hbridge using fun T => N.chooseBridges H k T T
  let E := P.biUnion F
  let K := fun f : (V → Fin (Fintype.card V)) × (V → Fin (d*u)) =>
    H ∪ E ∪ U (roots C f.1) ∪ J (roots L f.2)
  refine ⟨C,L,K,hC,hL',hr.product hs,?_,?_⟩
  · intro f hmem
    obtain ⟨hr',hs'⟩ := mem_product.mp hmem
    refine ⟨((hH.union (validUnion P hv)).union (hu _)).union (hj _),?_⟩
    have c1 := card_biUnion_le_card_mul P F (2*m) (fun z _ => hf z)
    have c2 : E.card ≤ 2*(Fintype.card V*d) := by
      apply c1.trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hp
    have c3 : (U (roots C f.1)).card ≤ 6*(Fintype.card V*d) := by
      apply ((hU _).trans (Nat.mul_le_mul_right _ (hR _ hr'))).trans
      exact le_of_eq (by ring)
    have c4 : (J (roots L f.2)).card ≤ 144*(Fintype.card V*d) := by
      apply ((hJ _).trans (Nat.mul_le_mul_right k (Nat.mul_le_mul (hS _ hs') (hS _ hs')))).trans
      rw [show 12*b*(12*b)*k = 144*(b*b*k) by ring]
      exact Nat.mul_le_mul_left _ hk
    apply (card_union_le _ _).trans
    have c5 := card_union_le H E
    have c6 := card_union_le (H ∪ E) (U (roots C f.1))
    omega
  · intro z hz
    have inc (f) : H ⊆ K f := subset_union_left.trans (subset_union_left.trans subset_union_left)
    have incF (f) : F z ⊆ K f := (inUnion F hz).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
    by_cases hl : d*(k+1) ≤ 6*(D z).card
    · have hd' : D z ≠ ∅ := by
        intro he'
        have := Nat.mul_pos hd (Nat.succ_pos k)
        rw [he',card_empty,mul_zero] at hl
        exact (not_lt_of_ge hl) this
      have ha := (hsep z).resolve_left hd'
      have hlarge : Fintype.card V ≤ (D z).card*(6*d) :=
        ht.trans ((Nat.mul_le_mul_left d hl).trans (le_of_eq (by ring)))
      have hhit : R.card ≤ 5*(hits R C (D z)).card := clippedSingle hC _ hn hn hlarge
      refine ⟨hits R C (D z) ×ˢ S,product_subset_product (filter_subset _ _) (Subset.refl _),?_,?_⟩
      · change (R ×ˢ S).card ≤ _
        rw [card_product,card_product,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      intro f hm
      obtain ⟨v,hv',hrv⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_product.mp hm).1).2
      by_contra bad
      rcases h z _ (inc f) (incF f) bad with ⟨_,hnr⟩|⟨hh,_,_⟩
      · exact hnr v hv' (hroot _ _ (subset_union_right.trans subset_union_left) v hrv)
      · rw [ha,card_empty,mul_zero] at hh
        have := Nat.mul_pos hd (Nat.succ_pos m)
        exact (not_lt_of_ge hh) this
    by_cases hab : d*(m+1) ≤ 12*(A z).card ∧ d*(m+1) ≤ 12*(B z).card
    · have small (X : Finset V) (h : d*(m+1) ≤ 12*X.card) : d*u ≤ 2*(X.card*6) :=
        (Nat.mul_le_mul_left d hu').trans (h.trans (le_of_eq (by ring)))
      have hhit : S.card ≤ 81*(hits (hits S L (A z)) L (B z)).card :=
        clippedBoth hL' _ _ hdu hn (small _ hab.1) (small _ hab.2) hcap
      refine ⟨R ×ˢ hits (hits S L (A z)) L (B z),product_subset_product (Subset.refl _)
        ((filter_subset _ _).trans (filter_subset _ _)),?_,?_⟩
      · change (R ×ˢ S).card ≤ _
        rw [card_product,card_product,mul_left_comm]
        exact Nat.mul_le_mul_left _ hhit
      intro f hm
      obtain ⟨hy,hb⟩ := mem_filter.mp (mem_product.mp hm).2
      obtain ⟨a,haa,hsa⟩ := not_disjoint_iff.mp (mem_filter.mp hy).2
      obtain ⟨b,hbb,htb⟩ := not_disjoint_iff.mp hb
      by_contra bad
      obtain ⟨_,_,hnb⟩ := (h z _ (inc f) (incF f) bad).resolve_left (fun h => hl h.1)
      exact hnb a haa b hbb (hbridge _ _ (inc f) subset_union_right a hsa b htb)
    refine ⟨R ×ˢ S,Subset.rfl,by change (R ×ˢ S).card ≤ _; omega,?_⟩
    intro f _
    by_contra bad
    obtain ⟨ha,hb,_⟩ := (h z _ (inc f) (incF f) bad).resolve_left (fun h => hl h.1)
    exact hab ⟨ha,hb⟩
end LocalError.Network
