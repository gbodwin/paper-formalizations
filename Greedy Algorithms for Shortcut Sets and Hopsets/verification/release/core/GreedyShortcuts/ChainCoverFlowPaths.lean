import GreedyShortcuts.ChainCoverIntegralFlow

/-! Expand each original reachability chain into one unit path. A marked
traversal is used precisely for each vertex of the chain. -/
namespace GreedyShortcuts.ChainCoverFlow

open DirectedPaths ChainUnion SimpleGraph Finset
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}

private theorem chain_in_walk (C : Chain G) (h : 0 < C.length) :
    ∃ s t,∃ p : DWalk s t, Allowed G p ∧ C.support ⊆ p.support.toFinset := by
  let s := C.node ⟨0,h⟩
  have coverPrefix (j : ℕ) (hj : j<C.length) :
      ∃ p : DWalk s (C.node ⟨j,hj⟩), Allowed G p ∧
        ∀ (i : Fin C.length), i.val ≤ j → C.node i ∈ p.support := by
    induction j with
    | zero =>
      refine ⟨.nil,allowed_nil G s,?_⟩
      intro i hi
      have he : i = ⟨0,h⟩ := Fin.ext (by change i.val = 0; omega)
      simp [s,he]
    | succ j ih =>
      have hj' : j<C.length := by omega
      obtain ⟨p,hp,hpre⟩ := ih hj'
      obtain ⟨q,hq⟩ := C.forward ⟨j,hj'⟩ ⟨j+1,hj⟩ (Nat.lt_succ_self _)
      refine ⟨p.append q,(allowed_append G p q).mpr ⟨hp,hq⟩,?_⟩
      intro i hi
      apply (Walk.mem_support_append_iff p q).mpr
      by_cases hpre' : i.val ≤ j
      · exact Or.inl (hpre i hpre')
      · have he : i = ⟨j+1,hj⟩ := Fin.ext (by change i.val = j+1; omega)
        exact Or.inr (he.symm ▸ q.end_mem_support)
  obtain ⟨p,hp,hs⟩ := coverPrefix (C.length-1) (by omega)
  refine ⟨_,_,p,hp,?_⟩
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact List.mem_toFinset.mpr (hs i (by have := i.isLt; omega))

private def middle (M : Finset V) (x : V) : Vertex V :=
  if x ∈ M then Vertex.mark x else Vertex.bypass x

omit [Fintype V] in
private theorem entry_adj_middle (M : Finset V) (x : V) :
    (⊤ : SimpleGraph (Vertex V)).Adj (Vertex.entry x) (middle M x) := by
  by_cases hx : x ∈ M <;> simp [middle,hx,Vertex.entry,Vertex.mark,Vertex.bypass]

omit [Fintype V] in
private theorem middle_adj_exit (M : Finset V) (x : V) :
    (⊤ : SimpleGraph (Vertex V)).Adj (middle M x) (Vertex.exit x) := by
  by_cases hx : x ∈ M <;> simp [middle,hx,Vertex.exit,Vertex.mark,Vertex.bypass]

private def expand (M : Finset V) {s t : V} (p : DWalk s t) :
    DWalk (Vertex.entry s) (Vertex.exit t) :=
  match p with
  | @Walk.nil _ _ s => .cons (entry_adj_middle M s) (.cons (middle_adj_exit M s) .nil)
  | @Walk.cons _ _ s u _ _ q => .cons (entry_adj_middle M s)
      (.cons (middle_adj_exit M s) (.cons (by simp [Vertex.entry,Vertex.exit]) (expand M q)))

omit [Fintype V] in
private theorem entry_middle_edge (M : Finset V) (x : V) :
    edge G (Vertex.entry x) (middle M x) := by
  by_cases hx : x ∈ M <;> simp [middle,hx,edge,Vertex.entry,Vertex.mark,Vertex.bypass]

omit [Fintype V] in
private theorem middle_exit_edge (M : Finset V) (x : V) :
    edge G (middle M x) (Vertex.exit x) := by
  by_cases hx : x ∈ M <;> simp [middle,hx,edge,Vertex.exit,Vertex.mark,Vertex.bypass]

private theorem expand_allowed (M : Finset V) {s t : V} (p : DWalk s t) (hp : Allowed G p) :
    Allowed (edge G) (expand M p) := by
  induction p with
  | @nil s =>
    simp only [expand,allowed_cons,allowed_nil,entry_middle_edge,middle_exit_edge,and_self]
  | @cons s u t h q ih =>
    obtain ⟨he,hq⟩ := (allowed_cons _ h q).mp hp
    have hc : edge G (Vertex.exit s) (Vertex.entry u) := ⟨h.ne,he⟩
    rw [expand]
    refine (allowed_cons _ _ _).mpr ⟨entry_middle_edge M s,?_⟩
    refine (allowed_cons _ _ _).mpr ⟨middle_exit_edge M s,?_⟩
    exact (allowed_cons _ _ _).mpr ⟨hc,ih hq⟩

omit [Fintype V] in
private theorem expand_mark_mem (M : Finset V) {s t : V} (p : DWalk s t) (v : V) :
    Vertex.mark v ∈ (expand M p).support ↔ v ∈ M ∧ v ∈ p.support := by
  induction p with
  | @nil s =>
    change Vertex.mark v ∈ [Vertex.entry s,middle M s,Vertex.exit s] ↔ v ∈ M ∧ v ∈ [s]
    by_cases hs : s ∈ M <;> by_cases hv : v=s <;>
      simp [middle,hs,hv,Vertex.entry,Vertex.exit,Vertex.mark,Vertex.bypass]
  | @cons s u t h q ih =>
    change Vertex.mark v ∈ Vertex.entry s :: middle M s :: Vertex.exit s :: (expand M q).support ↔
      v ∈ M ∧ v ∈ s :: q.support
    simp only [List.mem_cons,ih]
    by_cases hs : s ∈ M <;> by_cases hv : v=s <;>
      simp [middle,hs,hv,Vertex.entry,Vertex.exit,Vertex.mark,Vertex.bypass]

private def finish (t : V) : DWalk (Vertex.exit t) .sink :=
  .cons (by simp [Vertex.exit]) .nil

private def liftPath (M : Finset V) {s t : V} (p : DWalk s t) :
    DWalk (.source : Vertex V) .sink :=
  .cons (by simp [Vertex.entry]) ((expand M p).append (finish t))

private theorem liftPath_allowed (M : Finset V) {s t : V} (p : DWalk s t) (hp : Allowed G p) :
    Allowed (edge G) (liftPath M p) := by
  unfold liftPath
  refine (allowed_cons _ _ _).mpr ⟨edge_source_entry G s,?_⟩
  exact (allowed_append _ _ _).mpr
    ⟨expand_allowed M p hp,(allowed_cons _ _ _).mpr ⟨edge_exit_sink G t,allowed_nil _ _⟩⟩

omit [Fintype V] in
private theorem liftPath_mark_mem (M : Finset V) {s t : V} (p : DWalk s t) (v : V) :
    Vertex.mark v ∈ (liftPath M p).support ↔ v ∈ M ∧ v ∈ p.support := by
  change Vertex.mark v ∈ .source :: ((expand M p).append (finish t)).support ↔ _
  rw [List.mem_cons,Walk.mem_support_append_iff,expand_mark_mem]
  have hn : Vertex.mark v ∉ (finish t).support := by
    change Vertex.mark v ∉ [Vertex.exit t,.sink]
    simp [Vertex.mark,Vertex.exit]
  have he : Vertex.mark v ≠ (.source : Vertex V) := by simp [Vertex.mark]
  simp only [hn,he,false_or,or_false]

private theorem traverse_mark_or_start {x y : Vertex V} (p : DWalk x y) (hp : Allowed (edge G) p)
    (v : V) : Vertex.mark v ∈ p.support ↔
      x = Vertex.mark v ∨ 0 < traverse p (Vertex.entry v) (Vertex.mark v) := by
  induction p with
  | nil => simp [traverse,eq_comm]
  | @cons x z y h q ih =>
    obtain ⟨he,hq⟩ := (allowed_cons _ h q).mp hp
    by_cases hz : z = Vertex.mark v
    · have hx : x = Vertex.entry v := (edge_into_mark G x v).mp (hz ▸ he)
      simp [Walk.support_cons,ih hq,traverse,hx,hz]
    · have hn : Vertex.mark v ≠ z := Ne.symm hz
      simp [Walk.support_cons,ih hq,traverse,hz,hn,eq_comm]

/-- A chain, including an empty slot, gives a legal unit path whose marked
arcs record that chain's exact vertex set. -/
theorem chain_unit_path (C : Chain G) :
    ∃ p : DWalk (.source : Vertex V) .sink, Allowed (edge G) p ∧
      ∀ v, 0 < traverse p (Vertex.entry v) (Vertex.mark v) ↔ v ∈ C.support := by
  by_cases h : 0 < C.length
  · obtain ⟨s,t,p,hp,hchain⟩ := chain_in_walk C h
    let q := liftPath C.support p
    have hq := liftPath_allowed C.support p hp
    refine ⟨q,hq,fun v => ?_⟩
    have h := traverse_mark_or_start q hq v
    have hn : (Vertex.source : Vertex V) ≠ Vertex.mark v := by simp [Vertex.mark]
    simp only [hn,false_or] at h
    rw [← h,liftPath_mark_mem]
    exact ⟨And.left,fun hv => ⟨hv,List.mem_toFinset.mp (hchain hv)⟩⟩
  · let q : DWalk (.source : Vertex V) .sink := .cons (by simp) .nil
    have hzero : C.length = 0 := by omega
    have hcard : C.support.card = 0 := C.support_card.trans hzero
    refine ⟨q,by simp [q,edge],?_⟩
    intro v
    simp [q,traverse,Vertex.entry,Finset.card_eq_zero.mp hcard]

end GreedyShortcuts.ChainCoverFlow
