import Amplification.Counting

open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem buy (G : SimpleGraph V) (F : V × V → Finset (V × V))
    (hF : ∀ q, Route G q.1 q.2 (F q)) (r : ℕ) (hr : 0 < r) (P : Finset (V × V)) :
    ∃ A : Finset (V × V), Uses G A ∧
      A.card * r^2 ≤ Fintype.card V * (4*r^3 + P.card) ∧
      ∀ H : SimpleGraph V, Uses H A →
        ∀ q ∈ P, H.edist q.1 q.2 ≤ G.edist q.1 q.2 + 2 := by
  induction hd : P.card using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases h : ∀ x, (hit G F P x).card ≤ r^2
    · have hu : Uses G (P.biUnion F) := by
        intro a ha
        obtain ⟨q,_,hf⟩ := mem_biUnion.mp ha
        exact (hF q).valid a hf
      refine ⟨P.biUnion F,hu,?_,?_⟩
      · have hc := sparse hu r hr fun x =>
          (local_sum hF x).trans (Nat.mul_le_mul_right 3 (h x))
        exact (Nat.mul_le_mul_right _ hc).trans (by
          rw [mul_assoc, mul_assoc 4, ← pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.le_add_right ..))
      intro H hH q hq
      exact ((hF q).exactPath H (fun a ha => hH a (mem_biUnion.mpr ⟨q,hq,ha⟩))).trans
        (le_self_add)
    push Not at h
    obtain ⟨x,hx⟩ := h
    let Q := P \ hit G F P x
    have he : Q.card + (hit G F P x).card = P.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    obtain ⟨A,ha,ca,sa⟩ := ih _ (by omega : Q.card < d) _ rfl
    obtain ⟨B,hb,cb,sb⟩ := bfs G x
    refine ⟨A ∪ B,?_,?_,?_⟩
    · intro a hu
      exact (mem_union.mp hu).elim (ha a) (hb a)
    · calc
        _ ≤ (A.card + B.card) * r^2 := Nat.mul_le_mul_right _ (card_union_le ..)
        _ ≤ Fintype.card V * (4*r^3 + Q.card) + Fintype.card V * (hit G F P x).card :=
          by rw [add_mul]; exact Nat.add_le_add ca (Nat.mul_le_mul cb hx.le)
        _ = _ := by rw [← mul_add, add_assoc, he, hd]
    intro H hH q hq
    by_cases hq' : q ∈ hit G F P x
    · obtain ⟨a,ha'⟩ := (mem_filter.mp hq').2
      obtain ⟨ha'',hadj⟩ := mem_filter.mp ha'
      have hbfs := sb H fun b h => hH b (mem_union_right _ h)
      calc
        _ ≤ H.edist q.1 x + H.edist x q.2 := SimpleGraph.edist_triangle
        _ ≤ G.edist q.1 x + G.edist x q.2 := by
          rw [edist_comm (u := x) (v := q.2), edist_comm (G := G) (u := x) (v := q.2)]
          exact add_le_add (hbfs _) (hbfs _)
        _ ≤ _ := (hF q).reroute a ha'' x hadj
    · exact sa H (fun a h => hH a (mem_union_left _ h)) q (mem_sdiff.mpr ⟨hq,hq'⟩)

theorem realize {A : Finset (V × V)} (ha : Uses G A) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Uses H A ∧ H.edgeFinset.card ≤ A.card := by
  let B := A.image (fun e => s(e.1,e.2))
  refine ⟨fromEdgeSet ↑B, (fromEdgeSet_le G).mpr ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a,hm,rfl⟩ := mem_image.mp he.1
    exact ha a hm
  · intro a hm
    exact (fromEdgeSet_adj _).mpr ⟨mem_image_of_mem _ hm,(ha a hm).ne⟩
  · apply le_trans _ (show B.card ≤ A.card from card_image_le)
    apply card_le_card
    rw [← Finset.coe_subset, coe_edgeFinset, edgeSet_fromEdgeSet]
    exact Set.sdiff_subset

/-- Theorems 1.2 and 4.1, integer-power form. No connectedness assumption. -/
theorem pairwise_two (G : SimpleGraph V) (P : Finset (V × V)) :
    ∃ H : SimpleGraph V, Spans G H P 2 ∧
      H.edgeFinset.card^3 ≤ (10 * Fintype.card V)^3 * P.card := by
  by_cases hp : P.card = 0
  · rw [card_eq_zero.mp hp]
    exact ⟨⊥, by simp [Spans]⟩
  have hp' : 0 < P.card := Nat.pos_of_ne_zero hp
  have ex : ∃ r : ℕ, P.card ≤ r^3 :=
    ⟨P.card, by simpa using Nat.pow_le_pow_right hp' (by decide : 1 ≤ 3)⟩
  let r := Nat.find ex
  have hpr : P.card ≤ r^3 := Nat.find_spec ex
  have hr : 0 < r := Nat.pos_of_ne_zero fun e => by simp [e,hp] at hpr
  have hc : r^3 ≤ 8 * P.card := by
    by_cases h : r = 1
    · rw [h]; omega
    have hm : (r-1)^3 < P.card := Nat.lt_of_not_ge
      (Nat.find_min ex (show r-1 < r by omega))
    calc
      _ ≤ (2*(r-1))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*(r-1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm.le
  choose F hF using fun q : V × V => route_exists G q.1 q.2
  obtain ⟨A,ha,ca,sa⟩ := buy G F hF r hr P
  obtain ⟨H,sub,hu,ch⟩ := realize ha
  refine ⟨H,⟨sub,by simpa using sa H hu⟩,?_⟩
  let n := Fintype.card V
  have bound : A.card ≤ 5*n*r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hr (n := 2))
    exact ca.trans ((Nat.mul_le_mul_left n (Nat.add_le_add_left hpr _)).trans (by
      change n * (4*r^3 + r^3) ≤ _
      exact le_of_eq (by ring)))
  calc
    _ ≤ (5*n*r)^3 := Nat.pow_le_pow_left (ch.trans bound) _
    _ = (5*n)^3 * r^3 := mul_pow .. 
    _ ≤ (5*n)^3 * (8*P.card) := Nat.mul_le_mul_left _ hc
    _ = (10*n)^3 * P.card := by ring

end
end Amplification
