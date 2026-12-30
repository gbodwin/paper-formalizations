import Hierarchy.HighSchedule
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Fintype
noncomputable section
variable {V : Type} [Fintype V] {γ K R : ℕ}

/-- The spanner parts of 5.15, with girth interpreted as infinite for forests. -/
theorem theorem_5_15_spanner (G : SimpleGraph V) (hg : 0 < γ) (hn : 0 < card V)
    (h : ↑(2*γ+1 : ℕ) ≤ G.egirth) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤ highSize (card V) γ K (R+4*γ) ∧
      Satisfies G S K R γ := by
  obtain ⟨D,c,⟨T⟩⟩ := highBuild (G := input G) h hg hn (by omega : 1 ≤ K) R
  exact ⟨_,(Nat.cast_le.mpr (edges _ _)).trans c,T.satisfies hg hk hr⟩

theorem theorem_5_15_additive (G : SimpleGraph V) (hg : 0 < γ) (hn : 0 < card V)
    (h : ↑(2*γ+1 : ℕ) ≤ G.egirth) :
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤
      (13+6*γ:ℝ)*(card V:ℝ)^((1:ℝ)+1/(2*γ+1:ℝ)) ∧
      S ≤ G ∧ ∀ x y, G.Reachable x y → S.Reachable x y ∧ S.dist x y ≤ G.dist x y + 6*γ := by
  let r := 2 + ∑ p : V × V, G.dist p.1 p.2
  obtain ⟨D,c,⟨T⟩⟩ := highBuild (G := input G) h hg hn (by decide : 1 ≤ 1) r
  refine ⟨(subgraph (input G) D).simple,?_,fun {_ _} e => e.1,?_⟩
  · apply le_trans (Nat.cast_le.mpr (edges _ _))
    apply c.trans
    have hd : den γ 1 = 2*γ+1 := by unfold den;norm_num;omega
    simp only [highSize,highH,show numerator 1 = 0 by decide,Nat.cast_zero,zero_div,
      Real.rpow_zero,mul_one,hd]
    push_cast
    exact le_of_eq (by ring)
  · intro x y p
    have w := ((shortest_iff (G := input G)).mpr ⟨p,rfl⟩).1
    have l : G.dist x y ≤ r := by
      exact le_trans (Finset.single_le_sum (f := fun q : V × V => G.dist q.1 q.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (x,y))) (Nat.le_add_left _ _)
    have hr : 2 ≤ r := Nat.le_add_right _ _
    obtain ⟨i,u,b⟩ := T.stretch hr le_rfl hg w (by rw [pow_one];exact l)
    obtain ⟨v,hv⟩ := toMathlib (G := (subgraph (input G) D).simple) u
    refine ⟨⟨v⟩,(SimpleGraph.dist_le v).trans ?_⟩
    change i ≤ G.dist x y + complete r γ (2*γ) 1 at b
    simp [complete,incomplete,extra] at b
    omega
end
end Hierarchy.Upper
