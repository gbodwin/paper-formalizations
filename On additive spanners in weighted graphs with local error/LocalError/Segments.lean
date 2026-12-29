import LocalError.SplitMetric

namespace LocalError.Network.Split
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} (D : N.Split)

theorem segment {x y : V} (a : N.G.Adj x y) :
    ∃ q : D.net.G.Walk (some x) (some y), D.net.cost q = N.w s(x,y) ∧
      ∀ e ∈ q.edges, D.net.w e ≤ N.w s(x,y) := by
  have hu : D.net.G.Adj (some D.u) none := Or.inl rfl
  have hv : D.net.G.Adj (some D.v) none := Or.inr rfl
  let l := Walk.cons hu (Walk.cons hv.symm .nil)
  have hl : D.net.cost l = N.w s(D.u,D.v) := by
    simp only [l,cost_cons,cost_nil,add_zero,D.left]
    rw [Sym2.eq_swap (a := none),D.right,D.total]
  by_cases h : s(x,y) = D.e
  · rw [h]
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨l,hl,?_⟩
      intro e he
      exact ((peak_bound l).2 e he).trans ((peak_le l).trans hl.le)
    · refine ⟨l.reverse,by rw [cost_reverse,hl],?_⟩
      intro e he
      exact ((peak_bound l.reverse).2 e he).trans
        ((peak_le _).trans ((cost_reverse l).le.trans hl.le))
  · have ha : D.net.G.Adj (some x) (some y) := And.intro a h
    refine ⟨.cons ha .nil,by rw [cost_cons,cost_nil,add_zero];rfl,?_⟩
    intro e he
    simp at he
    subst e
    exact le_rfl

theorem lift {s t : V} (p : N.G.Walk s t) (w : ℝ) (hp : ∀ e ∈ p.edges, N.w e ≤ w) :
    ∃ q : D.net.G.Walk (some s) (some t), D.net.cost q = N.cost p ∧
      ∀ e ∈ q.edges, D.net.w e ≤ w := by
  induction p with
  | nil => exact ⟨.nil,by simp,by simp⟩
  | @cons x y z a p ih =>
    obtain ⟨q,hq,hb⟩ := ih (fun _ he => hp _ (by simp [he]))
    obtain ⟨l,hl,ha⟩ := D.segment a
    refine ⟨l.append q,by rw [cost_append,cost_cons,hl,hq],?_⟩
    intro e he
    rw [Walk.edges_append,List.mem_append] at he
    exact he.elim (fun he' => (ha e he').trans (hp s(x,y) (by simp))) (hb e)
end LocalError.Network.Split
