import FixedStretch.MetricBridge

namespace FixedStretch.Grouping
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- A greedy packing of large cliques for an arbitrary relation. -/
theorem partition {X : Type} [DecidableEq X] (R : X → X → Prop)
    (q r : ℕ) (U : Finset X) (h : U.card ≤ r*q) :
    ∃ c : X → Option (Fin r),
      (∀ i ∈ U, ∀ j ∈ U, ∀ b, c i = some b → c j = some b → R i j) ∧
      ∀ S ⊆ U, (∀ i ∈ S, c i = none) → (∀ i ∈ S, ∀ j ∈ S, R i j) → S.card ≤ q := by
  induction r generalizing U with
  | zero =>
    refine ⟨fun _ => none,by simp,fun S hs _ _ => ?_⟩
    have := card_le_card hs
    simp at h
    subst U
    simp at this
    simp [this]
  | succ r ih =>
    by_cases H : ∃ A ⊆ U, q < A.card ∧ ∀ i ∈ A, ∀ j ∈ A, R i j
    · obtain ⟨A,ha,hl,hr⟩ := H
      obtain ⟨c,hc,hsmall⟩ := ih (U \ A) (by
        rw [card_sdiff_of_subset ha]
        rw [Nat.succ_mul] at h
        omega)
      refine ⟨fun i => if i ∈ A then some 0 else (c i).map Fin.succ,?_,?_⟩
      · intro i hi j hj b h₁ h₂
        by_cases hx : i ∈ A
        · by_cases hy : j ∈ A
          · exact hr i hx j hy
          simp [hx] at h₁
          subst b
          cases e : c j <;> simp [hy,e] at h₂
        by_cases hy : j ∈ A
        · simp [hy] at h₂
          subst b
          cases e : c i <;> simp [hx,e] at h₁
        simp only [ite_eq_right hx,Option.map_eq_some_iff] at h₁
        simp only [ite_eq_right hy,Option.map_eq_some_iff] at h₂
        obtain ⟨x,hi',rfl⟩ := h₁
        obtain ⟨y,hj',he⟩ := h₂
        exact hc i (mem_sdiff.mpr ⟨hi,hx⟩) j (mem_sdiff.mpr ⟨hj,hy⟩) x hi'
          (by simpa [Fin.succ_injective _ he] using hj')
      · intro S hs hnone hR
        have ho : ∀ i ∈ S, i ∉ A := by
          intro i hi hA
          simpa [hA] using hnone i hi
        exact hsmall S (fun i hi => mem_sdiff.mpr ⟨hs hi,ho i hi⟩)
          (fun i hi => by simpa [ho i hi] using hnone i hi) hR
    · refine ⟨fun _ => none,by simp,?_⟩
      exact fun S hs _ hR => le_of_not_gt fun hg => H ⟨S,hs,hg,hR⟩

/-- Pad a set of at most b elements to b optional labels. -/
noncomputable def pack {X : Type} (b : ℕ) (S : Finset X) (i : Fin b) : Option X :=
  if h : i.val < S.card then some ((S.equivFin.symm ⟨i.val,h⟩).val) else none

theorem unpack {X : Type} {b : ℕ} {S : Finset X} (hs : S.card ≤ b) (x : X) :
    x ∈ S ↔ ∃ i, pack b S i = some x := by
  constructor
  · intro hx
    let j := S.equivFin ⟨x,hx⟩
    refine ⟨⟨j.val,j.isLt.trans_le hs⟩,?_⟩
    unfold pack
    rw [dite_eq_left j.isLt]
    change some (S.equivFin.symm j).val = _
    simp [j]
  · rintro ⟨i,hi⟩
    unfold pack at hi
    split at hi
    · cases Option.some.inj hi
      exact Subtype.property _
    contradiction

theorem pack_inj {X : Type} {b : ℕ} {S T : Finset X}
    (hs : S.card ≤ b) (ht : T.card ≤ b) (h : pack b S = pack b T) : S = T := by
  ext x
  rw [unpack hs,unpack ht,h]

variable {X : Type} [Fintype X] [DecidableEq X]
noncomputable def joint (H : SimpleGraph X) (a b : X) : Finset X :=
  univ.filter fun z => H.Adj a z ∧ H.Adj b z

def Near (H : SimpleGraph X) (f : ℕ) (a b : X) : Prop :=
  2*f < (joint H a b).card

omit [Fintype X] in
theorem bad_card (F : Finset (Sym2 X)) (a : X) (T : Finset X) :
    (T.filter fun z => s(a,z) ∈ F).card ≤ F.card := by
  let S := T.filter fun z => s(a,z) ∈ F
  have he : S.image (fun z => s(a,z)) ⊆ F := by
    intro e h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  have hl := card_le_card he
  rw [card_image_of_injective _ (by intro x y h; simp only [Sym2.eq_iff] at h; grind)] at hl
  exact hl

theorem near_walk {H : SimpleGraph X} {f : ℕ} {a b : X}
    (h : Near H f a b) (F : Finset (Sym2 X)) (hf : F.card ≤ f) :
    ∃ p : (H.deleteEdges F).Walk a b, p.length = 2 := by
  let T := joint H a b
  let A := T.filter fun z => s(a,z) ∈ F
  let B := T.filter fun z => s(b,z) ∈ F
  have hl : (A ∪ B).card < T.card := by
    apply lt_of_le_of_lt (card_union_le A B)
    have hx : A.card ≤ f := (bad_card F a T).trans hf
    have hy : B.card ≤ f := (bad_card F b T).trans hf
    exact lt_of_le_of_lt (by omega : A.card+B.card ≤ 2*f) h
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card hl
  obtain ⟨ha,hb⟩ := (mem_filter.mp hz).2
  have ha' : (H.deleteEdges F).Adj a z := deleteEdges_adj.mpr
    ⟨ha,fun e => hn (mem_union_left _ (mem_filter.mpr ⟨hz,e⟩))⟩
  have hb' : (H.deleteEdges F).Adj b z := deleteEdges_adj.mpr
    ⟨hb,fun e => hn (mem_union_right _ (mem_filter.mpr ⟨hz,e⟩))⟩
  exact ⟨.cons ha' hb'.symm.toWalk,rfl⟩
end FixedStretch.Grouping
