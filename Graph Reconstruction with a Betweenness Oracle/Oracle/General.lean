import Oracle.Query
open SimpleGraph Classical
noncomputable section
namespace Oracle
variable {V : Type} {G H : SimpleGraph V} {X : Finset V} {r u v a b : V}

/-- The data computable from the ancestry matrix. -/
structure Same (G H : SimpleGraph V) (r : V) (X : Finset V) : Prop where
  left : Star G r X
  right : Star H r X
  anc : ∀ a ∈ X, ∀ v ∈ X, Bet G r a v ↔ Bet H r a v

theorem Same.layer (s : Same G H r X) (hv : v ∈ X) : G.dist r v = H.dist r v :=
  le_antisymm (s.left.depth_le s.right (fun a ha b hb => (s.anc a ha b hb).mp) hv)
    (s.right.depth_le s.left (fun a ha b hb => (s.anc a ha b hb).mpr) hv)

theorem Same.offset (s : Same G H r X) (hv : v ∈ X) (h : Bet G r a v) :
    G.dist a v = H.dist a v := by
  have ha := s.left.closed hv h
  have := ((s.anc a ha v hv).mp h).2.2
  have := h.2.2
  have := s.layer hv
  have := s.layer ha
  omega

theorem upward (S : Star G r X) (hu : u ∈ X) (lt : G.dist r u < G.dist r v) :
    G.Adj u v ↔ Bet G r u v ∧ G.dist r u + 1 = G.dist r v := by
  rw [← dist_eq_one_iff_adj]
  constructor
  · intro e
    have := (S.reach hu).dist_triangle_left v
    exact ⟨⟨S.reach hu,(dist_eq_one_iff_adj.mp e).reachable,by omega⟩,by omega⟩
  · rintro ⟨h,he⟩
    have := h.2.2
    omega

theorem Same.up (s : Same G H r X) (hu : u ∈ X) (hv : v ∈ X)
    (lt : G.dist r u < G.dist r v) : G.Adj u v ↔ H.Adj u v := by
  rw [upward s.left hu lt,upward s.right hu (by rwa [← s.layer hu,← s.layer hv]),
      s.anc u hu v hv,s.layer hu,s.layer hv]

structure Fork (G : SimpleGraph V) (r u v a b : V) : Prop where
  level : G.dist r u = G.dist r v
  common : Bet G r a u
  other : Bet G r a v
  edge : G.Adj a b
  step : Bet G a b u
  misses : ¬Bet G r b v

theorem fork_exists (S : Star G r X) (hu : u ∈ X) (hv : v ∈ X)
    (e : G.dist r u = G.dist r v) (ne : u ≠ v) : ∃ a b, Fork G r u v a b := by
  let C := X.filter fun a => Bet G r a u ∧ Bet G r a v
  have hr : r ∈ C := Finset.mem_filter.mpr ⟨S.root,endpoint.mpr (S.reach hu),endpoint.mpr (S.reach hv)⟩
  obtain ⟨a,ha,mx⟩ := Finset.exists_max_image C (G.dist r) ⟨_,hr⟩
  obtain ⟨_,au,av⟩ := Finset.mem_filter.mp ha
  have n : a ≠ u := by
    rintro rfl
    exact (av.strict ne).ne e
  obtain ⟨b,ab,bu⟩ := first au.2.1 n
  obtain ⟨rb,ra⟩ := au.insert bu
  refine ⟨a,b,e,au,av,ab,bu,fun bv => ?_⟩
  exact (ra.strict ab.ne).not_ge (mx b (Finset.mem_filter.mpr ⟨S.closed hu rb,rb,bv⟩))

theorem Fork.transfer (f : Fork G r u v a b) (s : Same G H r X)
    (hu : u ∈ X) (hv : v ∈ X) : Fork H r u v a b := by
  obtain ⟨rb,ra⟩ := f.common.insert f.step
  have ha := s.left.closed hu f.common
  have hb := s.left.closed hu rb
  exact ⟨by rw [← s.layer hu,← s.layer hv,f.level],
    (s.anc _ ha _ hu).mp f.common,(s.anc _ ha _ hv).mp f.other,
    (s.up ha hb (ra.strict f.edge.ne)).mp f.edge,
    (((s.anc _ ha _ hb).mp ra).join ((s.anc _ hb _ hu).mp rb)).2,
    fun h => f.misses ((s.anc _ hb _ hv).mpr h)⟩

/-- Claim 11. Both tests are made with b as the first endpoint. -/
theorem Fork.test (f : Fork G r u v a b) :
    G.Adj u v ↔ ¬Bet G b a v ∧ Bet G b u v := by
  have e := dist_eq_one_iff_adj.mpr f.edge
  have d := dist_eq_one_iff_adj.mpr f.edge.symm
  have := f.level
  have := f.common.2.2
  have := f.other.2.2
  have := f.step.2.2
  have := (f.common.insert f.step).2.2.2
  have rb := f.common.1.trans f.edge.reachable
  have bv := f.edge.symm.reachable.trans f.other.2.1
  have uv := f.common.2.1.symm.trans f.other.2.1
  have := rb.dist_triangle_left v
  have := f.edge.symm.reachable.dist_triangle_left v
  have := f.step.2.1.dist_triangle_left v
  have n : G.dist r b + G.dist b v ≠ G.dist r v := fun eq => f.misses ⟨rb,bv,eq⟩
  rw [← dist_eq_one_iff_adj]
  constructor
  · intro h
    exact ⟨fun w => by have := w.2.2; omega,⟨f.step.2.1,uv,by omega⟩⟩
  · rintro ⟨na,yes⟩
    have : G.dist b a + G.dist a v ≠ G.dist b v :=
      fun eq => na ⟨f.edge.symm.reachable,f.other.2.1,eq⟩
    have := yes.2.2
    omega

theorem claim11 {P : SimpleGraph V → Prop} (hu : u ∈ X) (hv : v ∈ X)
    (s : ∀ H, P H → Same G H r X) (S : Star G r X) :
    Learns P (fun H => H.Adj u v) 2 := by
  by_cases ne : u = v
  · exact free False fun H _ => by simp [ne]
  rcases lt_trichotomy (G.dist r u) (G.dist r v) with lt | e | gt
  · exact free (G.Adj u v) fun H h => propext ((s H h).up hu hv lt)
  · obtain ⟨a,b,f⟩ := fork_exists S hu hv e ne
    apply (one b a v).next (l := 1)
    intro L _
    apply (one b u v).post
    intro H h K k eq
    rw [(f.transfer (s H h.1) hu hv).test,(f.transfer (s K k.1) hu hv).test,
      h.2,k.2,eq]
  · exact free (G.Adj v u) fun H h => propext (((s H h).up hv hu gt).trans (H.adj_comm v u))

theorem claim12 (X : Finset V) (r : V) :
    Learns (fun G => Star G r X) (fun G (u v : ↥X) => G.Adj u v) (3 * X.card^2) := by
  have q := allPairs (P := fun G => Star G r X) (k := 1)
    (fun G (u v : ↥X) => Bet G r u v) (fun u v => one r u v)
  rw [show 3 * X.card^2 = Fintype.card (↥X)^2 * 2 + Fintype.card (↥X)^2 * 1 by simp; ring]
  apply q.next
  intro G S
  apply allPairs
  intro u v
  exact claim11 u.2 v.2 (G := G) (r := r) (fun H h => ⟨S,h.1,fun a ha b hb =>
    iff_of_eq (congrFun (congrFun h.2 ⟨a,ha⟩) ⟨b,hb⟩).symm⟩) S


variable [Fintype V]

theorem claim10 :
    Learns (fun _ : SimpleGraph V => True) (fun G => G.Reachable) (Fintype.card V ^ 2) := by
  rw [← mul_one (Fintype.card V ^ 2)]
  apply allPairs
  intro u v
  simpa only [endpoint] using (one (P := fun _ => True) u u v)

def comp (G : SimpleGraph V) (u : V) := Finset.univ.filter (G.Reachable u)

@[simp] theorem comp_mem : v ∈ comp G u ↔ G.Reachable u v := by simp [comp]

theorem roots (G : SimpleGraph V) :
    ∃ R : V → V, (∀ u, G.Reachable u (R u)) ∧ ∀ u v, G.Reachable u v → R u = R v := by
  have existsR (s : Finset V) (h : s.Nonempty) : ∃ a, a ∈ s := h
  let R (u : V) := (existsR (comp G u) ⟨u,by simp⟩).choose
  refine ⟨R,fun u => comp_mem.mp (Exists.choose_spec (existsR (comp G u) ⟨u,by simp⟩)),?_⟩
  intro u v h
  have e : comp G u = comp G v := by
    ext w
    simp only [comp_mem]
    exact ⟨h.symm.trans,h.trans⟩
  unfold R
  congr 1
  all_goals grind

theorem componentStar (h : H.Reachable = G.Reachable) (e : G.Reachable u r) :
    Star H r (comp G u) := by
  refine ⟨comp_mem.mpr e,fun {v} hv => ?_,fun {a v} _ ha => ?_⟩
  · rw [h]
    exact e.symm.trans (comp_mem.mp hv)
  · exact comp_mem.mpr (e.trans (by rw [← h]; exact ha.1))

/-- Theorem 9, with the exact worst-case bound including disconnected graphs.
Each column of the second batch uses the root of its endpoint's component. -/
theorem theorem9 (V : Type) [Fintype V] :
    Learns (fun _ : SimpleGraph V => True) (fun G => G) (4 * Fintype.card V ^ 2) := by
  rw [show 4 * Fintype.card V ^ 2 =
      (Fintype.card V ^ 2 * 2 + Fintype.card V ^ 2 * 1) + Fintype.card V ^ 2 by ring]
  apply claim10.next
  intro G _
  obtain ⟨R,hr,he⟩ := roots G
  apply (allPairs (k := 1) (fun H a v => Bet H (R v) a v) (fun a v => one _ _ _)).next
  intro L hL
  apply Learns.post (f := fun H => H.Adj)
  · apply allPairs
    intro u v
    by_cases h : G.Reachable u v
    · have S := componentStar hL.2 (hr u)
      apply claim11 (G := L) (r := R u) (X := comp G u) (by simp) (comp_mem.mpr h) _ S
      intro H hH
      refine ⟨S,componentStar hH.1.2 (hr u),fun a _ b hb => ?_⟩
      rw [he u b (comp_mem.mp hb)]
      exact iff_of_eq (congrFun (congrFun hH.2 a) b).symm
    · exact free False fun H hH => propext ⟨False.elim,fun e =>
        h (by rw [← hH.1.2]; exact e.reachable)⟩
  · intro H _ K _ e
    exact SimpleGraph.ext e.symm

end Oracle
