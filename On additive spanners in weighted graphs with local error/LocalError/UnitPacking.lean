import LocalError.Unit

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {T H : Finset (Sym2 V)}
  {s t : V} {W α : ℝ}

theorem unitPacking (ht : N.UnitTree T)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hw0 : 0 ≤ W) (hwT : W ≤ Fintype.card V)
    (p : N.G.Walk s t) (hs : N.Short p) (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ X : Finset V, α*N.cost p ≤ 3*(X.card:ℝ) ∧
      ∀ x ∈ X, N.Beside T p x (α*W) := by
  have hbound := (mul_le_of_le_one_left hw0 ha').trans hwT
  have haux : ∀ k : ℕ, ∀ s : V, ∀ p : N.G.Walk s t, p.length ≤ k → N.Short p →
      (∀ e ∈ p.edges, N.w e ≤ W) →
      ∃ X : Finset V, α*N.cost p ≤ 3*(X.card:ℝ) ∧
        ∀ x ∈ X, N.Beside T p x (α*W) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro y q hlen hsq hwq
      let B := N.ball T y (α*W)
      have hB := ball_count ht y hbound
      have hnear (x) (hx : x ∈ B) : N.Beside T q x (α*W) :=
        ⟨y,.nil,q,rfl,mem_ball.mp hx⟩
      by_cases hq : N.cost q ≤ 3*W
      · refine ⟨B,?_,hnear⟩
        unfold B
        linarith [mul_le_mul_of_nonneg_left hq ha]
      have hle := mul_le_of_le_one_left hw0 ha'
      obtain ⟨u,l,b,eq,bl,lo,hi⟩ := cross q hwq (show 0 ≤ 2*(α*W) by positivity) (by linarith)
      subst q
      obtain ⟨X,hX,h⟩ := ih b.length (bl.trans_le hlen) u b le_rfl
        (Short.right l b hsq) (fun e he => hwq e (by simp [he]))
      have dis : Disjoint B X := by
        refine disjoint_left.mpr ?_
        intro x hx hx'
        obtain ⟨v,f,c,eq,hv⟩ := h x hx'
        subst b
        obtain ⟨j,_,hj⟩ := (mem_ball.mp hx).trans hv.symm
        have hc := hsq (j.append c)
        simp only [cost_append] at hc
        linarith [cost_nonneg f]
      refine ⟨B ∪ X,?_,?_⟩
      · rw [card_union_of_disjoint dis,Nat.cast_add,cost_append]
        have hu := mul_le_mul_of_nonneg_left (show N.cost l ≤ 3*W by linarith) ha
        unfold B
        linarith
      intro x hx
      rcases mem_union.mp hx with hb | hx'
      · exact hnear _ hb
      obtain ⟨v,f,c,eq,hv⟩ := h x hx'
      exact ⟨v,l.append f,c,by rw [eq,Walk.append_assoc],hv⟩
  exact haux p.length s p le_rfl hs hw

/-- Lemma 10. Works for every unit-edge spanning tree and any supergraph
H. A uniform-radius selection even bounds the whole shortest length. -/
theorem lemma10 (ht : N.UnitTree T) (inc : T ⊆ H)
    (ha : 0 < α) (ha' : α ≤ 1) (hw0 : 0 ≤ W) (hwT : W ≤ Fintype.card V)
    (p : N.G.Walk s t) (hs : N.Short p) (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ X : Finset V, α*N.weight (buy H p)/10 ≤ (X.card:ℝ) ∧
      ∀ x ∈ X, N.Beside H p x (α*W) := by
  obtain ⟨X,hX,h⟩ := unitPacking ht ha.le ha' hw0 hwT p hs hw
  have hb : buy H p ⊆ p.edges.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp he)).1
  have hcost : N.weight (buy H p) ≤ N.cost p :=
    (N.weight_mono hb).trans (N.list_weight _).1
  refine ⟨X,by linarith [mul_le_mul_of_nonneg_left hcost ha.le, Nat.cast_nonneg (α:=ℝ) X.card],?_⟩
  intro x hx
  obtain ⟨v,l,r,eq,hv⟩ := h x hx
  exact ⟨v,l,r,eq,hv.mono inc⟩
end LocalError.Network
