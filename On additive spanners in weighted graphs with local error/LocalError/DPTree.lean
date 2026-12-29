import LocalError.DPBridge
namespace LocalError.DP
open Finset SimpleGraph Network
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w : Sym2 V → ℚ} {vs : List V} {x : V}

def firstEdge (T : Stage G x) (s : V) : Finset (Sym2 V) :=
  match fetch (s,0) T.rows with
  | none => ∅
  | some p => (p.edges.take 1).toFinset

def tree (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (x : V) : Output V :=
  let T := table G vs w univ x 0
  ⟨univ.biUnion (firstEdge T),T.slots⟩

variable {N : Network V} [DecidableRel N.G.Adj]

theorem first_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e) (x s : V) :
    let E := firstEdge (table N.G vs w univ x 0) s
    N.Valid E ∧ E.card ≤ 1 ∧
      ∀ p : N.G.Walk s x, N.Short p → s ≠ x →
        ∃ (v : V) (_a : N.G.Adj s v) (q : N.G.Walk v x),
          s(s,v) ∈ E ∧ N.Short q ∧ q.length < p.length ∧
          N.w s(s,v) + N.cost q ≤ N.cost p := by
  let T := table N.G vs w univ x 0
  have h : Best univ w (Fintype.card V-1) 0 (fetch (s,0) T.rows) := sweep_best hv le_rfl
  have aux (p : N.G.Walk s x) (hp : N.Short p) :
      ∃ r, fetch (s,0) T.rows = some r ∧ N.Short r ∧ r.length ≤ p.length := by
    have hl := hp.edgeBound
    rw [Walk.length_edges] at hl
    obtain ⟨r,hr,hm⟩ := h.2 p ⟨by omega,by simp [missing]⟩
    obtain ⟨he,hh⟩ := (DP.compare hw hm).resolve_left (not_lt_of_ge (hp r))
    exact ⟨r,hr,fun a => he.le.trans (hp a),hh⟩
  change let E := firstEdge T s; _
  unfold firstEdge
  cases he : fetch (s,0) T.rows with
  | none =>
    refine ⟨by simp [Valid],by simp,?_⟩
    intro p hp
    obtain ⟨r,hr,_⟩ := aux p hp
    rw [he] at hr
    contradiction
  | some q =>
    cases q with
    | nil => exact ⟨by simp [Valid],by simp,fun _ _ h => (h rfl).elim⟩
    | @cons s v x a r =>
      refine ⟨?_,by simp,?_⟩
      · intro e hm
        simp at hm
        exact hm ▸ N.G.mem_edgeSet.mpr a
      intro p hp _
      obtain ⟨q,hq,hs,hl⟩ := aux p hp
      obtain rfl := Option.some.inj (hq.symm.trans he)
      refine ⟨v,a,r,by simp,?_,hl,?_⟩
      · intro r'
        simpa using hs (.cons a r')
      · simpa using hs p

theorem tree_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e) (x : V) :
    let F := (DP.tree N.G vs w x).edges
    N.Valid F ∧ F.card ≤ Fintype.card V ∧ N.Rooted F x := by
  let E := firstEdge (table N.G vs w univ x 0)
  have hvalid (s : V) := (first_spec hv hw x s).1
  have hcard (s : V) := (first_spec hv hw x s).2.1
  have hb (s : V) := (first_spec hv hw x s).2.2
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

end LocalError.DP
