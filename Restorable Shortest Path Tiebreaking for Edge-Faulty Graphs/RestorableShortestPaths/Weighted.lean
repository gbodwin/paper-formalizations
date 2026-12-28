import Mathlib.Data.Fintype.Lattice
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.Linarith

/-! Weighted, undirected walks for the Afek et al. dependency (Theorem 11). -/
namespace RestorableShortestPaths.Weighted

open SimpleGraph
open scoped NNReal
variable {V : Type*} {G : SimpleGraph V} {s t x y : V}

def cost (w : Sym2 V → ℝ≥0) (p : G.Walk s t) : ℝ :=
  (p.edges.map (fun e => (w e : ℝ))).sum

@[simp] theorem cost_nil (w : Sym2 V → ℝ≥0) :
    cost w (Walk.nil : G.Walk s s) = 0 := rfl

@[simp] theorem cost_cons (w : Sym2 V → ℝ≥0) (h : G.Adj s t) (p : G.Walk t x) :
    cost w (.cons h p) = (w s(s,t) : ℝ) + cost w p := rfl

@[simp] theorem cost_append (w : Sym2 V → ℝ≥0) (p : G.Walk s t) (q : G.Walk t x) :
    cost w (p.append q) = cost w p + cost w q := by
  simp [cost, Walk.edges_append]

@[simp] theorem cost_reverse (w : Sym2 V → ℝ≥0) (p : G.Walk s t) :
    cost w p.reverse = cost w p := by simp [cost, Walk.edges_reverse]

theorem cost_nonneg (w : Sym2 V → ℝ≥0) (p : G.Walk s t) : 0 ≤ cost w p := by
  induction p with
  | nil => simp
  | cons h p ih => exact add_nonneg (NNReal.coe_nonneg _) ih

def Optimal (w : Sym2 V → ℝ≥0) (p : G.Walk s t) : Prop :=
  ∀ q : G.Walk s t, cost w p ≤ cost w q

def Replacement (w : Sym2 V → ℝ≥0) (e : Sym2 V) (p : G.Walk s t) : Prop :=
  e ∉ p.edges ∧ ∀ q : G.Walk s t, e ∉ q.edges → cost w p ≤ cost w q

/-- A finite graph admits an optimal surviving walk whenever it admits a surviving walk. -/
theorem exists_replacement [Fintype V] (w : Sym2 V → ℝ≥0) (e : Sym2 V)
    (p : G.Walk s t) (hp : e ∉ p.edges) : ∃ q : G.Walk s t, Replacement w e q := by
  classical
  let paths := {q : G.Path s t // e ∉ q.val.edges}
  let : Nonempty paths := ⟨⟨p.toPath, fun h => hp (p.edges_bypass_subset_edges h)⟩⟩
  obtain ⟨q,hq⟩ := Finite.exists_min (fun q : paths => cost w q.val.val)
  refine ⟨q.val.val, q.property, fun r hr => (hq ⟨r.toPath, fun h => hr (r.edges_bypass_subset_edges h)⟩).trans ?_⟩
  change (List.map (fun e => (w e : ℝ)) r.bypass.edges).sum ≤ _
  have hle {a b : List (Sym2 V)} (h : a.Sublist b) :
      (a.map (fun e => (w e : ℝ))).sum ≤ (b.map (fun e => (w e : ℝ))).sum := by
    induction h with
    | slnil => simp
    | cons e h ih => simp; linarith [NNReal.coe_nonneg (w e)]
    | cons_cons e h ih => simpa using ih
  exact hle r.edges_bypass_sublist_edges

private theorem split_first {e : Sym2 V} (p : G.Walk s t) (hp : e ∈ p.edges) :
    ∃ (a b : V) (h : G.Adj a b) (l : G.Walk s a) (r : G.Walk b t),
      e = s(a,b) ∧ e ∉ l.edges ∧ p = l.append (.cons h r) := by
  induction p with
  | nil => simp at hp
  | @cons u v z h p ih =>
    by_cases he : e = s(u,v)
    · exact ⟨u,v,h,.nil,p,he,by simp,rfl⟩
    · obtain ⟨a,b,hab,l,r,he',hl,hp'⟩ := ih (by simpa [he] using hp)
      exact ⟨a,b,hab,.cons h l,r,he',by simpa [he] using hl,by rw [hp']; rfl⟩

/-- Every original shortest walk to this vertex avoids the failed edge. -/
def Clean (w : Sym2 V → ℝ≥0) (e : Sym2 V) (s x : V) : Prop :=
  ∀ p : G.Walk s x, Optimal w p → e ∉ p.edges

private theorem clean_or_clean (w : Sym2 V → ℝ≥0) (e : Sym2 V) (he : 0 < (w e : ℝ))
    (l : G.Walk s x) (r : G.Walk x t) (hr : Replacement w e (l.append r)) :
    Clean (G := G) w e s x ∨ Clean (G := G) w e t x := by
  classical
  by_contra! hn
  obtain ⟨p, optp, badp⟩ : ∃ p : G.Walk s x, Optimal w p ∧ e ∈ p.edges := by
    simpa [Clean] using hn.1
  obtain ⟨q, optq, badq⟩ : ∃ q : G.Walk t x, Optimal w q ∧ e ∈ q.edges := by
    simpa [Clean] using hn.2
  obtain ⟨a,b,hab,pl,pr,ep,cleanp,rfl⟩ := split_first p badp
  obtain ⟨c,d,hcd,ql,qr,eq',cleanq,rfl⟩ := split_first q badq
  have hh := Sym2.eq_iff.mp (ep.symm.trans eq')
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hshort := hr.2 (pl.append ql.reverse) (by simp [Walk.edges_append, Walk.edges_reverse,cleanp,cleanq])
    have hp := optp l
    have hq := optq r.reverse
    simp only [cost_append,cost_reverse,cost_cons] at hshort hp hq
    rw [ep] at he
    linarith [cost_nonneg w pr, cost_nonneg w qr]
  · have hp := optp (pl.append qr)
    have hq := optq (ql.append pr)
    simp only [cost_append,cost_cons] at hp hq
    rw [← ep] at hp
    rw [← eq'] at hq
    linarith

private theorem clean_self (w : Sym2 V → ℝ≥0) (e : Sym2 V) (he : 0 < (w e : ℝ)) (s : V) :
    Clean (G := G) w e s s := by
  intro p hop hmem
  obtain ⟨a,b,hab,l,r,rfl,_,rfl⟩ := split_first p hmem
  have hle := hop .nil
  simp only [cost_append, cost_cons, cost_nil] at hle
  linarith [cost_nonneg w l, cost_nonneg w r]

private theorem boundary {P Q : V → Prop} (r : G.Walk x t) (hr : ¬r.Nil)
    (hp : P x) (hq : Q t) (hcover : ∀ v ∈ r.support, P v ∨ Q v) :
    ∃ (a b : V) (h : G.Adj a b) (l : G.Walk x a) (z : G.Walk b t),
      P a ∧ Q b ∧ r = l.append (.cons h z) := by
  induction r with
  | nil => exact (hr .nil).elim
  | @cons i j k h r ih =>
    by_cases hj : Q j
    · exact ⟨i,j,h,.nil,r,hp,hj,rfl⟩
    · have hsub (v) (hv : v ∈ r.support) : P v ∨ Q v :=
        hcover v (by simp [Walk.support_cons, hv])
      have hp' : P j := (hsub _ r.start_mem_support).resolve_right hj
      have hn : ¬ r.Nil := fun hn => hj (hn.eq ▸ hq)
      obtain ⟨a,b,hab,l,z,hpa,hqb,he⟩ := ih hn hp' hq hsub
      exact ⟨a,b,hab,.cons h l,z,hpa,hqb,by rw [he]; rfl⟩

/-- The middle-edge conclusion of v4 Theorem 11 for distinct endpoints with
a surviving walk. Both outside paths are universally quantified. Only the
weight of the failed edge needs to be strictly positive here. -/
theorem theorem11_distinct [Fintype V] (w : Sym2 V → ℝ≥0) (e : Sym2 V)
    (he : 0 < (w e : ℝ)) (hst : s ≠ t) (p : G.Walk s t) (hp : e ∉ p.edges) :
    ∃ (a b : V) (h : G.Adj a b), Nonempty (G.Walk s a) ∧ Nonempty (G.Walk b t) ∧
      ∀ (l : G.Walk s a) (r : G.Walk b t),
      Optimal w l → Optimal w r → Replacement w e (l.append (.cons h r)) := by
  classical
  obtain ⟨q,hq⟩ := exists_replacement w e p hp
  have cover (v : V) (hv : v ∈ q.support) :
      Clean (G := G) w e s v ∨ Clean (G := G) w e t v := by
    apply clean_or_clean w e he (q.takeUntil v hv) (q.dropUntil v hv)
    simpa using hq
  obtain ⟨a,b,hab,ql,qr,hca,hcb,eq⟩ :=
    boundary q (fun h => hst h.eq) (clean_self w e he s) (clean_self w e he t) cover
  subst q
  refine ⟨a,b,hab,⟨ql⟩,⟨qr⟩, fun l r hl hr => ?_⟩
  have hrev : Optimal w r.reverse := by
    intro z
    simpa using hr z.reverse
  have havoidl := hca l hl
  have havoidr : e ∉ r.edges := by simpa [Walk.edges_reverse] using hcb r.reverse hrev
  have hmid : e ≠ s(a,b) := fun h => hq.1 (by simp [Walk.edges_append,h])
  refine ⟨by simp [Walk.edges_append,havoidl,havoidr,hmid],fun z hz => ?_⟩
  apply le_trans _ (hq.2 z hz)
  simp only [cost_append,cost_cons]
  linarith [hl ql, hr qr]

/-- A reachable coincident endpoint always has the empty replacement shortest walk. -/
theorem theorem11_diagonal (w : Sym2 V → ℝ≥0) (e : Sym2 V) (s : V) :
    Replacement w e (.nil : G.Walk s s) :=
  ⟨by simp, fun q _ => cost_nonneg w q⟩

/-- Positive weights on actual graph edges rule out cycles in any minimizing surviving walk. -/
theorem replacement_isPath (w : Sym2 V → ℝ≥0) (pos : ∀ a ∈ G.edgeSet, 0 < (w a : ℝ))
    (e : Sym2 V) (p : G.Walk s t) (hp : Replacement w e p) : p.IsPath := by
  classical
  let f := fun e => (w e : ℝ)
  have compare {l r : List (Sym2 V)} (h : l.Sublist r) (hr : ∀ a ∈ r, 0 < f a) :
      (l.map f).sum ≤ (r.map f).sum ∧
      ((r.map f).sum ≤ (l.map f).sum → r.length ≤ l.length) := by
    induction h with
    | slnil => simp
    | cons a h ih =>
      have ⟨hle,_⟩ := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))
      have ha := hr a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      constructor
      · linarith
      · intro h'; exfalso; linarith
    | cons_cons a h ih =>
      obtain ⟨hle,heq⟩ := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, add_le_add_iff_left,
        Nat.add_le_add_iff_right]
      exact ⟨hle,heq⟩
  have hc := compare p.edges_bypass_sublist_edges (fun a ha => pos a (p.edges_subset_edgeSet ha))
  apply Walk.bypass_eq_self_iff_isPath.mp
  apply p.length_le_bypass_length_iff.mp
  simpa using hc.2 (hp.2 p.bypass (fun h => hp.1 (p.edges_bypass_subset_edges h)))

/-- The quantified optimal factors exist for any two reachable endpoints. -/
theorem exists_optimal [Fintype V] (w : Sym2 V → ℝ≥0) (p : G.Walk s t) :
    ∃ q : G.Walk s t, Optimal w q := by
  have avoids {i j : V} (r : G.Walk i j) : s(s,s) ∉ r.edges :=
    fun h => G.irrefl (r.adj_of_mem_edges h)
  obtain ⟨q,_,hq⟩ := exists_replacement w s(s,s) p (avoids p)
  exact ⟨q,fun r => hq r (avoids r)⟩

end RestorableShortestPaths.Weighted
