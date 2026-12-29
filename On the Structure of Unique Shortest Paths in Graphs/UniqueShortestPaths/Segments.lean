import UniqueShortestPaths.Support

/-! Contiguous subpaths of unique shortest walks, and the necessary simplicity and
consistency conditions of §1 and Theorem 3.12. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {V I : Type*} {E : Set (Arc V)}
namespace Path
variable {p q u : Path V}

theorem join_nodes (p q : Path V) (h : p.target = q.source) :
    (q.join p).nodes = p.nodes ++ q.nodes.tail := by
  induction p with
  | last a =>
    cases q <;> simp [source,target] at h <;> simp [nodes,join,h]
  | step a p ih => simp [nodes,join,ih h]

theorem join_walk (h : p.target = q.source) :
    (q.join p).Walk E ↔ p.Walk E ∧ q.Walk E := by
  have proper : (q.join p).Proper ↔ p.Proper ∧ q.Proper := by
    have hs (u : Path V) (he : u.target = q.source) : (q.join u).source = u.source := by
      cases u with
      | last => exact he.symm
      | step => rfl
    induction p with
    | last => simp [join,Proper]
    | step a p ih => simp [join,Proper,hs p h,ih h,and_assoc]
  constructor
  · rintro ⟨hp,hu⟩
    obtain ⟨ha,hb⟩ := proper.mp hp
    have he := (join_spec ha hb h).2.2.2.1
    rw [he] at hu
    exact ⟨⟨ha,fun e he => hu e (add_pos_of_pos_of_nonneg he (q.nonneg e))⟩,
      ⟨hb,fun e he => hu e (add_pos_of_nonneg_of_pos (p.nonneg e) he)⟩⟩
  · rintro ⟨hp,hq⟩
    refine ⟨proper.mpr ⟨hp.1,hq.1⟩,fun e he => ?_⟩
    rw [(join_spec hp.1 hq.1 h).2.2.2.1,Pi.add_apply] at he
    by_cases he' : 0 < p.flow e
    · exact hp.2 e he'
    exact hq.2 e (by linarith)

theorem split_after (p q : Path V) (l : List V) (h : p.nodes ++ l = q.nodes) :
    ∃ r : Path V, p.target = r.source ∧ r.join p = q := by
  induction p generalizing q with
  | last a =>
    refine ⟨q,?_,rfl⟩
    cases q <;> simp [nodes] at h <;> exact h.1
  | step a p ih =>
    cases q with
    | last b =>
      simp [nodes,p.nodes_ne_nil] at h
    | step b q =>
      obtain ⟨rfl,hq⟩ := List.cons.inj h
      obtain ⟨r,hr,he⟩ := ih q hq
      exact ⟨r,hr,congrArg (step a) he⟩

variable [Fintype V] {w : Vector V}

def Optimal (p : Path V) (E : Set (Arc V)) (w : Vector V) :=
  p.Walk E ∧ ∀ q : Path V, q.Walk E → q.source = p.source →
    q.target = p.target → q ≠ p → p.cost w < q.cost w

theorem Optimal.prefix (hq : q.Optimal E w) (hl : p.nodes <+: q.nodes) : p.Optimal E w := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr,rfl⟩ := split_after p q l hl
  obtain ⟨hp,hw⟩ := (join_walk hr).mp hq.1
  refine ⟨hp,fun t ht hs he hn => ?_⟩
  have hh := he.trans hr
  obtain ⟨a,b,_,d,_⟩ := join_spec ht.1 hw.1 hh
  obtain ⟨a',b',_,d',_⟩ := join_spec hp.1 hw.1 hr
  have hne : r.join t ≠ r.join p := by
    intro e
    have h := congrArg nodes e
    rw [join_nodes t r hh,join_nodes p r hr] at h
    exact hn (nodes_inj (List.append_cancel_right h))
  have hc := hq.2 _ ((join_walk hh).mpr ⟨ht,hw⟩) (a.trans (hs.trans a'.symm))
    (b.trans b'.symm) hne
  rw [cost_flow,cost_flow,d,d',add_dotProduct,add_dotProduct] at hc
  rw [cost_flow,cost_flow]
  linarith only [hc]

theorem Optimal.tail {a : V} (h : (step a p).Optimal E w) : p.Optimal E w := by
  refine ⟨⟨h.1.1.2,fun e he => h.1.2 e (add_pos_of_nonneg_of_pos
    (edge_nonneg a p.source e) he)⟩,fun t ht hs he hn => ?_⟩
  have hw : (step a t).Walk E := by
    refine ⟨⟨by rw [hs]; exact h.1.1.1,ht.1⟩,fun e hx => ?_⟩
    rw [flow,hs,Pi.add_apply] at hx
    by_cases h' : 0 < t.flow e
    · exact ht.2 e h'
    exact h.1.2 e (add_pos_of_pos_of_nonneg (by linarith) (p.nonneg e))
  have hc := h.2 _ hw rfl he (fun h' => hn (step.inj h').2)
  simpa [cost,hs] using hc

theorem Optimal.segment (hq : q.Optimal E w) (hl : p.nodes <:+: q.nodes) :
    p.Optimal E w := by
  obtain ⟨l,r,he⟩ := hl
  induction l generalizing q with
  | nil => exact hq.prefix ⟨r,by simpa using he⟩
  | cons a l ih =>
    cases q with
    | last b => simp [nodes,p.nodes_ne_nil] at he
    | step b q => exact ih hq.tail (List.cons.inj he).2

theorem Optimal.unique (hp : p.Optimal E w) (hq : q.Optimal E w)
    (hs : p.source = q.source) (ht : p.target = q.target) : p = q := by
  by_contra hn
  exact lt_asymm (hq.2 p hp.1 hs ht hn) (hp.2 q hq.1 hs.symm ht.symm (Ne.symm hn))

theorem Optimal.not_closed {a : V} (h : (step a p).Optimal E w) :
    (step a p).target ≠ a := by
  intro he
  let c := step a p
  have h0 := h.2 (last a) ⟨trivial,by simp [flow]⟩ rfl he.symm (by simp)
  have hj : c.target = c.source := he
  obtain ⟨hs,ht,_,hf,hl⟩ := join_spec h.1.1 h.1.1 hj
  have hne : c.join c ≠ c := by
    intro e
    have hn : 1 < c.nodes.length := by cases p <;> simp [c,nodes]
    change (c.join c).nodes.length + 1 = c.nodes.length + c.nodes.length at hl
    rw [e] at hl
    omega
  have h2 := h.2 _ ((join_walk hj).mpr ⟨h.1,h.1⟩) hs ht hne
  rw [cost_flow,cost_flow,hf,add_dotProduct] at h2
  rw [cost_flow,cost] at h0
  linarith only [h0,h2]

def ending (a : V) : List V → Path V
  | [] => last a
  | b :: l => step b (ending a l)

omit [Fintype V] in
theorem ending_spec (a : V) (l : List V) :
    (ending a l).nodes = l ++ [a] ∧ (ending a l).target = a := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons b l ih => simp [ending,nodes,target,ih]

theorem Optimal.simple (h : p.Optimal E w) : p.Simple := by
  induction p with
  | last => simp [Simple,nodes]
  | step a p ih =>
    refine List.nodup_cons.mpr ⟨fun ha => ?_,ih h.tail⟩
    obtain ⟨l,r,he⟩ := List.append_of_mem ha
    have hpre : (step a (ending a l)).nodes <+: (step a p).nodes :=
      ⟨r,by simp [nodes,(ending_spec a l).1,he]⟩
    exact (h.prefix hpre).not_closed (ending_spec a l).2

end Path

def Consistent (P : I → Path V) := ∀ i j (p q : Path V),
  p.nodes <:+: (P i).nodes → q.nodes <:+: (P j).nodes →
  p.source = q.source → p.target = q.target → p.source ≠ p.target → p = q

variable [Fintype V] {P : I → Path V}

theorem strong_regular (h : Strong P) : (∀ i, (P i).Simple) ∧ Consistent P := by
  obtain ⟨E,w,hw⟩ := h
  have ho (i : I) : (P i).Optimal E w := hw i
  exact ⟨fun i => (ho i).simple,fun i j _ _ hp hq hs ht _ =>
    ((ho i).segment hp).unique ((ho j).segment hq) hs ht⟩

end UniqueShortestPaths
