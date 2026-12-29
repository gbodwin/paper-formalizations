import LocalError.Graph

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s t x : V} {H : Finset (Sym2 V)}

/-- Exact routing toward a root, including all vertices in its component. -/
def Rooted (N : Network V) (H : Finset (Sym2 V)) (x : V) : Prop :=
  ∀ s, ∀ p : N.G.Walk s x, N.Route H s x (N.cost p)

theorem Rooted.via (h : N.Rooted H x) (p : N.G.Walk s x) (q : N.G.Walk x t) :
    N.Route H s t (N.cost p + N.cost q) := by
  have hq := (h _ q.reverse).symm
  rw [cost_reverse] at hq
  exact (h _ p).trans hq

/-- Lemma 6. A route through the root works for any attachment. -/
theorem lemma6 (h : N.Rooted H x) {y : V} (p : N.G.Walk s y) (q : N.G.Walk y t)
    (a : N.G.Adj y x) {W : ℝ} (ha : N.w s(y,x) ≤ W) :
    N.Route H s t (N.cost (p.append q) + 2 * W) := by
  apply (h.via (p.append (.cons a .nil)) (.cons a.symm q)).weaken
  rw [cost_append,cost_cons,cost_nil,cost_cons,Sym2.eq_swap (a := x),cost_append]
  linarith

/-- Every vertex buys only the first edge of its minimum-hop shortest path.
A suffix of the bought route provides the induction budget at the next vertex. -/
private theorem parent (N : Network V) [Fintype V] [DecidableEq V] (x s : V) :
    ∃ E : Finset (Sym2 V), N.Valid E ∧ E.card ≤ 1 ∧
      ∀ p : N.G.Walk s x, N.Short p → s ≠ x →
        ∃ (v : V) (_a : N.G.Adj s v) (q : N.G.Walk v x),
          s(s,v) ∈ E ∧ N.Short q ∧ q.length < p.length ∧
          N.w s(s,v) + N.cost q ≤ N.cost p := by
  classical
  by_cases h : ∃ p : N.G.Walk s x, N.Short p ∧ s ≠ x
  · have hex : ∃ k : ℕ, ∃ p : N.G.Walk s x, N.Short p ∧ p.length = k :=
      ⟨_,h.choose,h.choose_spec.1,rfl⟩
    obtain ⟨p,hp,hl⟩ := Nat.find_spec hex
    cases p with
    | nil => exact False.elim (h.choose_spec.2 rfl)
    | @cons u v w a q =>
      refine ⟨{s(s,v)},?_,by simp,?_⟩
      · intro e he
        rw [mem_singleton.mp he]
        exact (N.G.mem_edgeSet).mpr a
      intro r hr _
      refine ⟨v,a,q,by simp,?_,?_,?_⟩
      · intro q'
        simpa using hp (.cons a q')
      · have hm := Nat.find_min' hex (m := r.length) ⟨r,hr,rfl⟩
        rw [← hl, Walk.length_cons] at hm
        exact hm
      · simpa using hp r
  · exact ⟨∅, by simp [Valid], by simp, fun p hp hs => (h ⟨p,hp,hs⟩).elim⟩

theorem tree (N : Network V) [Fintype V] [DecidableEq V] (x : V) :
    ∃ H, N.Valid H ∧ H.card ≤ Fintype.card V ∧ N.Rooted H x := by
  choose E hvalid hcard hb using N.parent x
  let F := univ.biUnion E
  refine ⟨F,?_,?_,?_⟩
  · intro e he
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp he
    exact hvalid s e hs
  · apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) (fun v _ => hcard v)
  have ind : ∀ k : ℕ, ∀ s, ∀ p : N.G.Walk s x, N.Short p → p.length ≤ k →
      N.Route F s x (N.cost p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s p hp hl
      by_cases hs : s = x
      · subst s
        exact (refl _).weaken (cost_nonneg p)
      obtain ⟨v,a,q,he,hq,hlt,hw⟩ := hb s p hp hs
      have ha := step (H := F) a (mem_biUnion.mpr ⟨s,mem_univ _,he⟩)
      exact (ha.trans (ih q.length (hlt.trans_le hl) v q hq le_rfl)).weaken hw
  intro s p
  obtain ⟨q,hq⟩ := short_exists p
  exact (ind q.length s q hq le_rfl).weaken (hq p)

end LocalError.Network
