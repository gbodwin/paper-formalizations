import FixedStretch.Upper
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FixedStretch
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Definition 4 and B.1. B acts on vertex sequences, in both orientations. -/
def Clear (B : Set (List V)) (w : List V) : Prop :=
  ∀ l ∈ B, ¬ l <:+: w ∧ ¬ l.reverse <:+: w

noncomputable def routes (B : Set (List V)) (i : ℕ) (x : V × V) :=
  (G.finsetWalkLength i x.1 x.2).filter fun p => Clear B p.support

noncomputable def total (B : Set (List V)) (i : ℕ) :=
  ∑ x : V × V, (routes G B i x).card

/-- Each pair of terminals contributes the full ordered Cartesian square. -/
noncomputable def meets (B : Set (List V)) (i : ℕ) :=
  ∑ x : V × V, (routes G B i x).card ^ 2

private theorem cauchy {A : Type*} [Fintype A] (g : A → ℕ) :
    (∑ x, g x)^2 ≤ Fintype.card A * ∑ x, g x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) g

theorem meet_lower (B : Set (List V)) (i : ℕ) :
    (total G B i)^2 ≤ Fintype.card V ^ 2 * meets G B i := by
  simpa only [Fintype.card_prod,sq,total,meets] using
    cauchy (fun x => (routes G B i x).card)

/-- Lemma 7 with explicit regularity and surviving walk constants. -/
theorem lemma7 (B : Set (List V)) (i D C R : ℕ) (hi : i ≠ 0)
    (hu : ∀ x, G.degree x ≤ R*D)
    (hl : Fintype.card V * D^i ≤ C*total G B i) :
    (2*G.edgeFinset.card)^(2*i) ≤
      (R*Fintype.card V)^(2*i) * C^2 * meets G B i := by
  by_cases hz : Fintype.card V = 0
  · have h : IsEmpty V := Fintype.card_eq_zero_iff.mp hz
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hi]
  have he : 2*G.edgeFinset.card ≤ R*Fintype.card V*D := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine (sum_le_sum (s := univ) (fun x _ => hu x)).trans ?_
    simp only [sum_const,card_univ,smul_eq_mul]
    exact le_of_eq (by ring)
  have hD : D^(2*i) ≤ C^2 * meets G B i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card V ^ 2 by positivity)
    calc
      _ = (Fintype.card V * D^i)^2 := by rw [mul_pow,← pow_mul,mul_comm i 2]
      _ ≤ (C*total G B i)^2 := Nat.pow_le_pow_left hl _
      _ ≤ _ := by
        rw [mul_pow]
        exact (Nat.mul_le_mul_left (C^2) (meet_lower G B i)).trans (le_of_eq (by ring))
  apply (Nat.pow_le_pow_left he (2*i)).trans
  rw [mul_pow _ D, mul_assoc _ (C^2)]
  exact Nat.mul_le_mul_left _ hD

theorem total_two :
    total G ∅ 2 = ∑ x, G.degree x ^ 2 := by
  have h : ∀ x : V × V, (routes G ∅ 2 x).card =
      ∑ y : V, if G.Adj y x.1 ∧ G.Adj y x.2 then 1 else 0 := by
    intro x
    have he : routes G ∅ 2 x = G.finsetWalkLength 2 x.1 x.2 := by simp [routes,Clear]
    rw [he,← G.card_set_walk_length_eq]
    refine (Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors x.1 x.2)).trans ?_
    rw [← Finset.card_filter]
    have he' : (univ.filter fun y => G.Adj y x.1 ∧ G.Adj y x.2) =
        (G.commonNeighbors x.1 x.2).toFinset := by
      ext y
      simp [mem_commonNeighbors,adj_comm]
    rw [he',Set.toFinset_card]
  unfold total
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← Finset.card_filter]
  have he : (univ.filter fun x : V × V => G.Adj y x.1 ∧ G.Adj y x.2) =
      G.neighborFinset y ×ˢ G.neighborFinset y := by
    ext x
    simp
  rw [he,card_product,card_neighborFinset_eq_degree,sq]

/-- Lemma 3. Two walks from a to c with middles b and d encode exactly
the rooted closed walk a,b,c,d,a including all coincidences. -/
theorem lemma3 : (2*G.edgeFinset.card)^4 ≤ Fintype.card V ^ 4 * meets G ∅ 2 := by
  have h := cauchy (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges,← total_two] at h
  calc
    _ = ((2*G.edgeFinset.card)^2)^2 := by ring
    _ ≤ (Fintype.card V * total G ∅ 2)^2 := Nat.pow_le_pow_left h 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ (meet_lower G ∅ 2)).trans (le_of_eq (by ring))

/-- The number of chosen oriented blockades of length i. -/
noncomputable def chosen (B : Set (List V)) (i : ℕ) :=
  ∑ x : V × V, ((G.finsetWalkLength i x.1 x.2).filter fun p => p.support ∈ B).card

/-- Instead of repeatedly deleting from the heaviest fiber, discard all
previously clear walks of each fiber above a fixed threshold. -/
def cut (B : Set (List V)) (i T : ℕ) : Set (List V) :=
  {l | ∃ x : V × V, ∃ p ∈ routes G B i x, p.support = l ∧ T < (routes G B i x).card}

theorem cut_length (B : Set (List V)) (i T : ℕ) :
    ∀ l ∈ cut G B i T, l.length = i+1 := by
  rintro _ ⟨x,p,hp,rfl,_⟩
  rw [Walk.length_support,mem_finsetWalkLength_iff.mp (mem_filter.mp hp).1]

theorem cut_bound (B : Set (List V)) (i T : ℕ) :
    T * chosen G (cut G B i T) i ≤ meets G B i := by
  unfold chosen meets
  rw [mul_sum]
  refine sum_le_sum ?_
  intro x _
  let S := (G.finsetWalkLength i x.1 x.2).filter fun p => p.support ∈ cut G B i T
  have hs : ∀ p ∈ S, p ∈ routes G B i x ∧ T < (routes G B i x).card := by
    intro p hp
    obtain ⟨hl,y,q,hq,he,ht⟩ := mem_filter.mp hp
    have hxy : y = x := by
      apply Prod.ext
      · rw [← q.head_support,← p.head_support]
        simp only [he]
      · rw [← q.getLast_support,← p.getLast_support]
        simp only [he]
    subst y
    exact ⟨mem_filter.mpr ⟨hl,he ▸ (mem_filter.mp hq).2⟩,ht⟩
  change T * S.card ≤ _
  by_cases hn : S.Nonempty
  · obtain ⟨p,hp⟩ := hn
    rw [sq]
    exact Nat.mul_le_mul (hs p hp).2.le (card_le_card (fun q hq => (hs q hq).1))
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem cut_cap (B : Set (List V)) (i T : ℕ) (x : V × V) :
    (routes G (B ∪ cut G B i T) i x).card ≤ T := by
  have sub : routes G (B ∪ cut G B i T) i x ⊆ routes G B i x := by
    intro p hp
    obtain ⟨hl,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hl,fun l h => hc l (Or.inl h)⟩
  by_cases h : (routes G B i x).card ≤ T
  · exact (card_le_card sub).trans h
  have hz : routes G (B ∪ cut G B i T) i x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact ((mem_filter.mp hp).2 p.support (Or.inr ⟨x,p,sub hp,rfl,lt_of_not_ge h⟩)).1
      (List.infix_refl _)
  simp [hz]

/-- Lemma 9. Q specifies the requested reciprocal fraction. The second
premise is the elementary lower count for extending every first edge. -/
theorem lemma9 (B : Set (List V)) (i f D C Q : ℕ) (hf : 1 ≤ f) (hC : 1 ≤ C)
    (hm : meets G B i ≤ C*G.edgeFinset.card*(f*D)^(i-1))
    (ha : G.edgeFinset.card*D^(i-1) ≤ total G ∅ i) :
    ∃ A : Set (List V), (∀ l ∈ A, l.length = i+1) ∧
      Q*chosen G A i ≤ total G ∅ i ∧
      ∀ x, (routes G (B ∪ A) i x).card ≤ C*f^(i-1)*Q := by
  let T := C*f^(i-1)*Q
  refine ⟨cut G B i T,cut_length G B i T,?_,cut_cap G B i T⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < C*f^(i-1) by positivity)
  rw [← mul_assoc]
  apply (cut_bound G B i T).trans
  apply hm.trans
  rw [mul_pow]
  exact (le_of_eq (by ring : C*G.edgeFinset.card*(f^(i-1)*D^(i-1)) =
    C*f^(i-1)*(G.edgeFinset.card*D^(i-1)))).trans (Nat.mul_le_mul_left _ ha)

end FixedStretch
