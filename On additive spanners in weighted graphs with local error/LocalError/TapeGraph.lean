import LocalError.Tapes
namespace LocalError.Network
open Finset Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

theorem tapeTwo (N : Network V) (vs : List V) (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (P : Finset (V × V)) (d m : ℕ)
    (hn : 0 < Fintype.card V) (ht : Fintype.card V ≤ d * (d*(m+1)))
    (hp : P.card*m ≤ Fintype.card V*d) :
    ∃ K : Finset V → Finset (Sym2 V),
      N.ConstantTrial P 2 (8*(Fintype.card V*d)) (passed V (d*(m+1)) 6)
        (fun f => K (picked vs f)) := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose A F hv hf hb hr using demand hL
  let R := passed V (d*(m+1)) 6
  have ht' := Nat.pos_of_mul_pos_left (hn.trans_le ht)
  have hsz (f) (h : f ∈ R) : (picked vs f).card ≤ 6*d := by
    apply (bounded hdv hvs f h).trans
    apply Nat.div_le_of_le_mul
    have b := Nat.mul_le_mul ht (min_le_left 6 (d*(m+1)))
    nlinarith
  have hs := passed_live 6 ht' hn
  choose U hu hU hroot using N.chooseTrees
  let Q := P.filter (fun z => (F z).card ≤ m)
  let E := Q.biUnion F
  let K := fun A => H ∪ E ∪ U A
  refine ⟨K,hs,?_,?_⟩
  · intro f hf'
    refine ⟨(hH.union (validUnion Q hv)).union (hu _),?_⟩
    have c1 : E.card ≤ Fintype.card V*d :=
      (card_biUnion_le_card_mul Q F m (fun _ hz => (mem_filter.mp hz).2)).trans
        ((Nat.mul_le_mul_right _ (card_le_card (filter_subset _ P))).trans hp)
    have c2 : (U (picked vs f)).card ≤ 6*(Fintype.card V*d) :=
      ((hU _).trans (Nat.mul_le_mul_right _ (hsz _ hf'))).trans (le_of_eq (by ring))
    apply (card_union_le _ _).trans
    have := card_union_le H E
    omega
  · intro z hz

    by_cases hsmall : (F z).card ≤ m
    · refine ⟨R,Subset.rfl,by unfold R; omega,fun f _ => ?_⟩
      exact (hb z).mono ((union_subset_union (Subset.refl _)
        (inUnion F (show z ∈ Q from mem_filter.mpr ⟨hz,hsmall⟩))).trans subset_union_left)
    have ha : d*(m+1) ≤ (A z).card*6 := by
      rw [mul_comm _ 6]
      exact (Nat.mul_le_mul_left d (Nat.lt_of_not_ge hsmall)).trans (hf z)
    obtain ⟨X,hx,hit,good⟩ := singleTape hdv hvs _ ht' hn ha
    refine ⟨X,hx,by omega,?_⟩
    intro f hmem
    obtain ⟨v,hv',ha'⟩ := not_disjoint_iff.mp (good f hmem)
    exact hr z v hv' _ (hroot _ _ subset_union_right _ ha')

theorem tapeFour (N : Network V) (vs : List V) (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (P : Finset (V × V)) (d b m k u : ℕ)
    (hn : 0 < Fintype.card V) (hu : 0 < u) (hu' : u ≤ m+1)
    (ht : Fintype.card V ≤ d * (d*(k+1))) (he : Fintype.card V ≤ 2*b * (d*u))
    (hcap : 2*(d*u) ≤ Fintype.card V*6)
    (hp : P.card*m ≤ Fintype.card V*d) (hk : b*b*k ≤ Fintype.card V*d) :
    ∃ K : Finset V → Finset V → Finset (Sym2 V),
      N.ConstantTrial P 4 (153*(Fintype.card V*d))
        (passed V (Fintype.card V) (6*d) ×ˢ passed V (d*u) 6)
        (fun f => K (picked vs f.1) (picked vs f.2)) := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose F D A B hv hf hsep h using dividedPlan hL m k
  let R := passed V (Fintype.card V) (6*d)
  let S := passed V (d*u) 6
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hn.trans_le ht)
  have hdu := Nat.mul_pos hd hu
  have hr := passed_live (6*d) hn hn
  have hs := passed_live 6 hdu hn
  have hR (f) (h : f ∈ R) : (picked vs f).card ≤ 6*d := by
    apply (bounded hdv hvs f h).trans
    rw [Nat.mul_div_cancel_left _ hn]
    exact min_le_left _ _
  have hS (f) (h : f ∈ S) : (picked vs f).card ≤ 12*b := by
    apply (bounded hdv hvs f h).trans
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul he (min_le_left 6 (d*u))).trans
    exact le_of_eq (by ring)
  choose U hu hU hroot using N.chooseTrees
  choose J hj hJ hbridge using fun T => N.chooseBridges H k T T
  let E := P.biUnion F
  let M := fun A B => H ∪ E ∪ U A ∪ J B
  let K := fun f : Tape V (Fintype.card V) (6*d) × Tape V (d*u) 6 =>
    M (picked vs f.1) (picked vs f.2)
  refine ⟨M,hr.product hs,?_,?_⟩
  · intro f hmem
    obtain ⟨hr',hs'⟩ := mem_product.mp hmem
    refine ⟨((hH.union (validUnion P hv)).union (hu _)).union (hj _),?_⟩
    have c1 := card_biUnion_le_card_mul P F (2*m) (fun z _ => hf z)
    have c2 : E.card ≤ 2*(Fintype.card V*d) := by
      apply c1.trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hp
    have c3 : (U (picked vs f.1)).card ≤ 6*(Fintype.card V*d) := by
      apply ((hU _).trans (Nat.mul_le_mul_right _ (hR _ hr'))).trans
      exact le_of_eq (by ring)
    have c4 : (J (picked vs f.2)).card ≤ 144*(Fintype.card V*d) := by
      apply ((hJ _).trans (Nat.mul_le_mul_right k (Nat.mul_le_mul (hS _ hs') (hS _ hs')))).trans
      rw [show 12*b*(12*b)*k = 144*(b*b*k) by ring]
      exact Nat.mul_le_mul_left _ hk
    apply (card_union_le _ _).trans
    have c5 := card_union_le H E
    have c6 := card_union_le (H ∪ E) (U (picked vs f.1))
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
      obtain ⟨X,hx,hhit,hitD⟩ := singleTape hdv hvs _ hn hn hlarge
      refine ⟨X ×ˢ S,product_subset_product hx (Subset.refl _),?_,?_⟩
      · change (R ×ˢ S).card ≤ _
        rw [card_product,card_product,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by unfold R; omega)
      intro f hm
      obtain ⟨v,hv',hrv⟩ := not_disjoint_iff.mp (hitD _ (mem_product.mp hm).1)
      by_contra bad
      rcases h z _ (inc f) (incF f) bad with ⟨_,hnr⟩|⟨hh,_,_⟩
      · exact hnr v hv' (hroot _ _ (subset_union_right.trans subset_union_left) v hrv)
      · rw [ha,card_empty,mul_zero] at hh
        have := Nat.mul_pos hd (Nat.succ_pos m)
        exact (not_lt_of_ge hh) this
    by_cases hab : d*(m+1) ≤ 12*(A z).card ∧ d*(m+1) ≤ 12*(B z).card
    · have small (X : Finset V) (h : d*(m+1) ≤ 12*X.card) : d*u ≤ 2*(X.card*6) :=
        (Nat.mul_le_mul_left d hu').trans (h.trans (le_of_eq (by ring)))
      obtain ⟨X,hx,hhit,hitAB⟩ := bothTape hdv hvs _ _ hdu hn
        (small _ hab.1) (small _ hab.2) hcap
      refine ⟨R ×ˢ X,product_subset_product (Subset.refl _) hx,?_,?_⟩
      · change (R ×ˢ S).card ≤ _
        rw [card_product,card_product,mul_left_comm]
        exact Nat.mul_le_mul_left _ hhit
      intro f hm
      obtain ⟨hy,hb⟩ := hitAB _ (mem_product.mp hm).2
      obtain ⟨a,haa,hsa⟩ := not_disjoint_iff.mp hy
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
