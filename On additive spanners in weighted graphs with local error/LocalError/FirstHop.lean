import LocalError.ExactWalk
namespace LocalError.Ordered
open Finset SimpleGraph Network
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

def hop (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) (x s : V) :=
  match optimum vs w (fun p : G.Walk s x => p.length) with
  | none => ∅
  | some p => p.edges.take 1 |>.toFinset

def rooted (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) (x : V) :=
  univ.biUnion (hop G vs w x)

variable {N : Network V} [DecidableRel N.G.Adj] {vs : List V} {w : Sym2 V → ℚ}

theorem hop_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e) (x s : V) :
    let E := hop N.G vs w x s
    N.Valid E ∧ E.card ≤ 1 ∧
      ∀ p : N.G.Walk s x, N.Short p → s ≠ x →
        ∃ (v : V) (_a : N.G.Adj s v) (q : N.G.Walk v x),
          s(s,v) ∈ E ∧ N.Short q ∧ q.length < p.length ∧
          N.w s(s,v) + N.cost q ≤ N.cost p := by
  unfold hop
  cases h : optimum vs w (fun p : N.G.Walk s x => p.length) with
  | none => exact ⟨by simp [Valid],by simp,fun p => (disconnected hv h p).elim⟩
  | some p =>
    obtain ⟨hp,hl⟩ := optimal hv hw h
    cases p with
    | nil => exact ⟨by simp [Valid],by simp,fun _ _ h => (h rfl).elim⟩
    | @cons s v x a q =>
      refine ⟨?_,by simp,?_⟩
      · intro e he
        simp at he
        exact he ▸ N.G.mem_edgeSet.mpr a
      intro r hr _
      refine ⟨v,a,q,by simp,?_,?_,?_⟩
      · intro q'
        simpa using hp (.cons a q')
      · exact (by simpa using (hl r hr) : q.length + 1 ≤ r.length)
      · simpa using hp r

theorem rooted_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e) (x : V) :
    let F := rooted N.G vs w x
    N.Valid F ∧ F.card ≤ Fintype.card V ∧ N.Rooted F x := by
  let E := hop N.G vs w x
  have hvalid (s : V) := (hop_spec hv hw x s).1
  have hcard (s : V) := (hop_spec hv hw x s).2.1
  have hb (s : V) := (hop_spec hv hw x s).2.2
  let F := univ.biUnion E
  refine ⟨?_,?_,?_⟩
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

end LocalError.Ordered
