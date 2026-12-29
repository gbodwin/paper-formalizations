import LocalError.Trials
import LocalError.Plan

namespace LocalError.Network
open Finset Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

theorem trialTwo (N : Network V) (P : Finset (V × V)) (d m : ℕ)
    (hn : 0 < Fintype.card V) (ht : Fintype.card V ≤ d * (d*(m+1)))
    (hp : P.card*m ≤ Fintype.card V*d) :
    ∃ (B : Finset (Fin (d*(m+1)))), ∃ K, B.card = min 4608 (d*(m+1)) ∧
      N.Trial P 2 (9218*(Fintype.card V*d)) (accepts V B (9216*d)) K := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose A F hv hf hb hr using demand hL
  obtain ⟨B,S,hB,rfl,hs,hsz,hit⟩ := sample V d 6 _ hn ht (by decide)
  choose U hu hU hroot using N.chooseTrees
  let Q := P.filter (fun z => (F z).card ≤ m)
  let E := Q.biUnion F
  let K := fun f => H ∪ E ∪ U (roots B f)
  refine ⟨B,K,hB,hs,?_,?_⟩
  · intro f hf'
    refine ⟨(hH.union (validUnion Q hv)).union (hu _),?_⟩
    have c1 : E.card ≤ Fintype.card V*d :=
      (card_biUnion_le_card_mul Q F m (fun _ hz => (mem_filter.mp hz).2)).trans
        ((Nat.mul_le_mul_right _ (card_le_card (filter_subset _ P))).trans hp)
    have c2 : (U (roots B f)).card ≤ 9216*(Fintype.card V*d) :=
      ((hU _).trans (Nat.mul_le_mul_right _ (hsz _ hf'))).trans (le_of_eq (by ring))
    apply (card_union_le _ _).trans
    have := card_union_le H E
    omega
  · intro z hz
    obtain ⟨X,hX,hx,h⟩ := hit (A z)
    refine ⟨X,hX,(Nat.mul_le_mul_right _ (by decide : 128 ≤ 384)).trans hx,?_⟩
    intro f _hf hno
    by_cases hsmall : (F z).card ≤ m
    · exact (hb z).mono ((union_subset_union (Subset.refl _)
        (inUnion F (show z ∈ Q from mem_filter.mpr ⟨hz,hsmall⟩))).trans subset_union_left)
    obtain ⟨v,hv',ha⟩ := h f _hf hno
      ((Nat.mul_le_mul_left d (Nat.lt_of_not_ge hsmall)).trans (hf z))
    exact hr z v ha _ (hroot _ _ subset_union_right _ hv')

theorem trialFour (N : Network V) (P : Finset (V × V)) (d b m k : ℕ)
    (hn : 0 < Fintype.card V)
    (ht : Fintype.card V ≤ d * (d*(k+1))) (he : Fintype.card V ≤ b * (d*(m+1)))
    (hp : P.card*m ≤ Fintype.card V*d) (hk : b*b*k ≤ Fintype.card V*d) :
    ∃ (C : Finset (Fin (d*(k+1)))) (L : Finset (Fin (d*(m+1)))), ∃ K,
      C.card = min 4608 (d*(k+1)) ∧ L.card = min 9216 (d*(m+1)) ∧
      N.Trial P 4 (339747843*(Fintype.card V*d))
        ((accepts V C (9216*d)) ×ˢ (accepts V L (18432*b))) K := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose F D A B hv hf h using plan hL m k
  obtain ⟨C,R,hC,rfl,hr,hR,hD⟩ := sample V d 6 _ hn ht (by decide)
  obtain ⟨L,S,hL',rfl,hs,hS,hA⟩ := sample V b 12 _ hn he (by decide)
  let R := accepts V C (9216*d)
  let S := accepts V L (18432*b)
  choose U hu hU hroot using N.chooseTrees
  choose J hj hJ hbridge using fun T => N.chooseBridges H k T T
  let E := P.biUnion F
  let K := fun f : (V → Fin (d*(k+1))) × (V → Fin (d*(m+1))) =>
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
    have c3 : (U (roots C f.1)).card ≤ 9216*(Fintype.card V*d) := by
      apply ((hU _).trans (Nat.mul_le_mul_right _ (hR _ hr'))).trans
      exact le_of_eq (by ring)
    have c4 : (J (roots L f.2)).card ≤ 339738624*(Fintype.card V*d) := by
      apply ((hJ _).trans (Nat.mul_le_mul_right k (Nat.mul_le_mul (hS _ hs') (hS _ hs')))).trans
      rw [show 1536*12*b*(1536*12*b)*k = 339738624*(b*b*k) by ring]
      exact Nat.mul_le_mul_left _ hk
    apply (card_union_le _ _).trans
    have c5 := card_union_le H E
    have c6 := card_union_le (H ∪ E) (U (roots C f.1))
    omega
  · intro z hz'
    obtain ⟨X,hx,hX,hd⟩ := hD (D z)
    obtain ⟨Y,hy,hY,ha⟩ := hA (A z)
    obtain ⟨Z,hz,hZ,hb⟩ := hA (B z)
    refine ⟨(X ×ˢ S) ∪ (R ×ˢ Y) ∪ (R ×ˢ Z),
      union_subset (union_subset (product_subset_product hx (Subset.refl _))
        (product_subset_product (Subset.refl _) hy)) (product_subset_product (Subset.refl _) hz),?_,?_⟩
    · have q1 := card_union_le (X ×ˢ S) (R ×ˢ Y)
      have q2 := card_union_le ((X ×ˢ S) ∪ (R ×ˢ Y)) (R ×ˢ Z)
      have q3 : 384*X.card*S.card ≤ R.card*S.card := Nat.mul_le_mul_right _ hX
      have q4 : 384*(R.card*Y.card) ≤ R.card*S.card := by
        rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hY
      have q5 : 384*(R.card*Z.card) ≤ R.card*S.card := by
        rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hZ
      rw [mul_assoc] at q3
      change _ ≤ (R ×ˢ S).card
      simp only [card_product] at q1 q2 ⊢
      omega
    · intro f hf' hno
      obtain ⟨hr',hs'⟩ := mem_product.mp hf'
      simp only [mem_union,not_or] at hno
      have inc : H ⊆ K f := subset_union_left.trans (subset_union_left.trans subset_union_left)
      intro p hp'
      by_contra hbad
      have incF : F z ⊆ K f := (inUnion F hz').trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left))
      rcases h z (K f) inc incF (fun good => hbad (good p hp')) with ⟨hl,hnr⟩ | ⟨ha',hb',hnb⟩
      · obtain ⟨v,hrv,hdv⟩ := hd _ hr' (fun hx' => hno.1.1 (mem_product.mpr ⟨hx',hs'⟩)) hl
        exact hnr v hdv (hroot _ _ (subset_union_right.trans subset_union_left) v hrv)
      · obtain ⟨a,hsa,haa⟩ := ha _ hs' (fun hy' => hno.1.2 (mem_product.mpr ⟨hr',hy'⟩)) ha'
        obtain ⟨b,htb,hbb⟩ := hb _ hs' (fun hz'' => hno.2 (mem_product.mpr ⟨hr',hz''⟩)) hb'
        exact hnb a haa b hbb (hbridge _ _ inc subset_union_right a hsa b htb)
end LocalError.Network
