import Final.Trigger
open SimpleGraph Finset Amplification
open scoped Classical
namespace Final
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V}
theorem purchase (F : V × V → Finset (V × V))
    (hF : ∀ q, Chain G q.1 q.2 (F q)) (r : ℕ) (hr : 0 < r) (P : Finset (V × V)) :
    ∃ A : Finset (Sym2 V), (∀ e ∈ A, e ∈ G.edgeSet) ∧
      A.card * r^2 ≤ Fintype.card V * (r^3 + P.card*5) ∧
      ∀ H : SimpleGraph V, (∀ e ∈ A, e ∈ H.edgeSet) →
        ∀ q ∈ P, H.edist q.1 q.2 ≤ G.edist q.1 q.2 + 2 := by
  induction hd : P.card using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases stop : ∀ x S, near G x S → S.card = r → (incident (residual F P) S).card < r^2
    · have hu : ∀ e ∈ residual F P, e ∈ G.edgeSet := by
        intro e he
        obtain ⟨q,_,hf⟩ := mem_biUnion.mp he
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
        exact (hF q).valid a ha
      refine ⟨residual F P,hu,?_,?_⟩
      · have hc := mark _ hu r hr stop univ
        simp [live] at hc
        exact (Nat.mul_le_mul_right _ hc).trans (by
          rw [mul_assoc,← pow_succ']; exact Nat.mul_le_mul_left _ (Nat.le_add_right ..))
      intro H hH q hq
      exact ((hF q).exactPath H (fun a ha =>
        hH _ (mem_biUnion.mpr ⟨q,hq,mem_image_of_mem _ ha⟩))).trans le_self_add
    push Not at stop
    obtain ⟨x,S,close,_,trigger⟩ := stop
    have hx := trigger.trans (progress hF close)
    let Q := P \ touched F P S
    have he : Q.card + (touched F P S).card = P.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have pos := Nat.pow_pos hr (n := 2)
    obtain ⟨A,ha,ca,sa⟩ := ih _ (by omega : Q.card < d) _ rfl
    obtain ⟨B,hb,cb,sb⟩ := bfs G x
    have cb' : (und B).card ≤ Fintype.card V := card_image_le.trans cb
    refine ⟨A ∪ und B,?_,?_,?_⟩
    · intro a hu
      rcases mem_union.mp hu with h|h
      · exact ha _ h
      obtain ⟨b,hm,rfl⟩ := mem_image.mp h
      exact hb b hm
    · calc
        _ ≤ (A.card + (und B).card) * r^2 := Nat.mul_le_mul_right _ (card_union_le ..)
        _ ≤ Fintype.card V * (r^3 + Q.card*5) + Fintype.card V * ((touched F P S).card*5) :=
          by rw [add_mul]; exact Nat.add_le_add ca (Nat.mul_le_mul cb' hx)
        _ = _ := by rw [← mul_add, add_assoc, ← add_mul, he, hd]
    intro H hH q hq
    by_cases hit : q ∈ touched F P S
    · have hbfs := sb H fun b h => hH _ (mem_union_right _ (mem_image_of_mem _ h))
      calc
        _ ≤ H.edist q.1 x + H.edist x q.2 := SimpleGraph.edist_triangle
        _ ≤ G.edist q.1 x + G.edist x q.2 := by
          rw [edist_comm (u := x) (v := q.2), edist_comm (G := G) (u := x) (v := q.2)]
          exact add_le_add (hbfs _) (hbfs _)
        _ ≤ _ := serve hF close hit
    · exact sa H (fun a h => hH a (mem_union_left _ h)) q (mem_sdiff.mpr ⟨hq,hit⟩)

theorem by_marking (G : SimpleGraph V) (P : Finset (V × V))
    (r : ℕ) (hr : 0 < r) (bound : P.card ≤ r^3) :
    ∃ H : SimpleGraph V, Spans G H P 2 ∧ H.edgeFinset.card ≤ 6 * Fintype.card V * r := by
  choose F hF using fun q : V × V => chains G q.1 q.2
  obtain ⟨A,ha,ca,sa⟩ := purchase F hF r hr P
  let H := fromEdgeSet (↑A : Set (Sym2 V))
  have sub : H ≤ G := (fromEdgeSet_le G).mpr fun e he => ha e he.1
  have incl : ∀ e ∈ A, e ∈ H.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hh : G.Adj x y := ha _ he
      exact (fromEdgeSet_adj _).mpr ⟨he,hh.ne⟩
  refine ⟨H,⟨sub,by simpa using sa H incl⟩,le_trans (b := A.card) ?_ ?_⟩
  · apply card_le_card
    rw [← Finset.coe_subset, coe_edgeFinset, edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hr (n := 2))
  exact ca.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right 5 bound) (r^3))).trans (by ring_nf; exact le_rfl))
end
end Final
