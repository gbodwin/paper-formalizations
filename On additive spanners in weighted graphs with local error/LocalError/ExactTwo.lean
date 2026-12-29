import LocalError.ExactTrial
import LocalError.Plan

namespace LocalError.Network
open Finset Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

theorem dividedPlan {N : Network V} {H : Finset (Sym2 V)} {d : ℕ} (L : N.Light d H) (m k : ℕ) (z : V × V) :
    ∃ (F : Finset (Sym2 V)) (D A B : Finset V), N.Valid F ∧ F.card ≤ 2*m ∧ (D = ∅ ∨ A = ∅) ∧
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
    · refine ⟨buy H p,∅,∅,∅,buy_valid _,(buy_card _).trans hs,.inl rfl,?_⟩
      intro K hK hF h
      exact (h (good ⟨p,buy_uses _ hK hF,le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hw.1)⟩)).elim
    by_cases hl : k < missing H p
    · obtain ⟨D,hD,hd⟩ := lemma1 L p hp hw.2
      refine ⟨∅,D,∅,∅,by simp [Valid],by simp,.inr rfl,?_⟩
      intro K _ _ h
      refine Or.inl ⟨(Nat.mul_le_mul_left d hl).trans hD,?_⟩
      intro v hv hr
      exact h (good (((hd v hv).hit hr).weaken (by linarith [hw.1])))
    obtain ⟨F,A,B,hF,hc,hA,hB,hb⟩ := window L p hp hw.2 m (by omega)
    refine ⟨F,∅,A,B,hF,hc,.inl rfl,?_⟩
    intro K hK hf h
    refine Or.inr ⟨hA,hB,?_⟩
    intro a ha b ht hbr
    exact h (good (hb K hK hf a ha b ht (fun q hq => hbr q (hq.trans (le_of_not_gt hl)))))
  exact ⟨∅,∅,∅,∅,by simp [Valid],by simp,.inl rfl,fun _ _ _ h =>
    (h (fun p => (hz ⟨p⟩).elim)).elim⟩


theorem exactTwo (N : Network V) (P : Finset (V × V)) (d m : ℕ)
    (hn : 0 < Fintype.card V) (ht : Fintype.card V ≤ d * (d*(m+1)))
    (hp : P.card*m ≤ Fintype.card V*d) :
    ∃ (B : Finset (Fin (d*(m+1)))), ∃ K, B.card = min 6 (d*(m+1)) ∧
      N.ConstantTrial P 2 (8*(Fintype.card V*d)) (pool V B) K := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose A F hv hf hb hr using demand hL
  obtain ⟨B,hB⟩ := clipped (d*(m+1)) 6
  have ht' := Nat.pos_of_mul_pos_left (hn.trans_le ht)
  have hsz (f) (h : f ∈ pool V B) : (roots B f).card ≤ 6*d := by
    apply (rootBudget h).trans
    apply Nat.div_le_of_le_mul
    have b := Nat.mul_le_mul ht (hB.le.trans (min_le_left _ _))
    nlinarith
  have hs := live V B ht' hn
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
    have c2 : (U (roots B f)).card ≤ 6*(Fintype.card V*d) :=
      ((hU _).trans (Nat.mul_le_mul_right _ (hsz _ hf'))).trans (le_of_eq (by ring))
    apply (card_union_le _ _).trans
    have := card_union_le H E
    omega
  · intro z hz

    by_cases hsmall : (F z).card ≤ m
    · refine ⟨pool V B,Subset.rfl,by omega,fun f _ => ?_⟩
      exact (hb z).mono ((union_subset_union (Subset.refl _)
        (inUnion F (show z ∈ Q from mem_filter.mpr ⟨hz,hsmall⟩))).trans subset_union_left)
    have ha : d*(m+1) ≤ (A z).card*6 := by
      rw [mul_comm _ 6]
      exact (Nat.mul_le_mul_left d (Nat.lt_of_not_ge hsmall)).trans (hf z)
    have hit := clippedSingle hB _ ht' hn ha
    refine ⟨hits (pool V B) B (A z),filter_subset _ _,by omega,?_⟩
    intro f hmem
    obtain ⟨v,hv',ha'⟩ := not_disjoint_iff.mp (mem_filter.mp hmem).2
    exact hr z v hv' _ (hroot _ _ subset_union_right _ ha')
end LocalError.Network
