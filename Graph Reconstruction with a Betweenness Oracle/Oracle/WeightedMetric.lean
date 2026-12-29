import Oracle.Rates

namespace Oracle.Weighted
open SimpleGraph Finset Classical
noncomputable section

/-- A finite undirected graph with arbitrary positive lengths in a linearly
ordered additive commutative group. The scale and all lengths are hidden. -/
structure Net (V : Type) where
  graph : SimpleGraph V
  finite : Finite V
  W : Type
  [group : AddCommGroup W]
  [order : LinearOrder W]
  [ordered : IsOrderedAddMonoid W]
  w : V → V → W
  sym : ∀ a b, w a b = w b a
  pos : ∀ {a b}, graph.Adj a b → 0 < w a b

attribute [instance] Net.group Net.order Net.ordered
variable {V : Type} {r a b u v : V}
namespace Net
variable (G : Net V)

abbrev Adj := G.graph.Adj
abbrev Reachable := G.graph.Reachable

def cost : {x y : V} → G.graph.Walk x y → G.W
  | _,_,.nil => 0
  | x,_,.cons (v := z) _ p => G.w x z + cost p

theorem append (p : G.graph.Walk r a) (q : G.graph.Walk a v) :
    G.cost (p.append q) = G.cost p + G.cost q := by
  induction p <;> simp_all [cost,add_assoc]

theorem reverse (p : G.graph.Walk a v) : G.cost p.reverse = G.cost p := by
  induction p with
  | nil => simp
  | @cons x y z h p ih => rw [Walk.reverse_cons,G.append,ih]; simp [cost,G.sym y x,add_comm]

theorem nonneg (p : G.graph.Walk a v) : 0 ≤ G.cost p := by
  induction p with
  | nil => simp [cost]
  | cons h _ ih => exact add_nonneg (G.pos h).le ih

/-- A minimum-cost walk cannot revisit a vertex. -/
theorem simple (p : G.graph.Walk r a) :
    ∃ q : G.graph.Walk r a, q.IsPath ∧ G.cost q ≤ G.cost p ∧
      (G.cost p ≤ G.cost q → p.IsPath) := by
  induction p with
  | nil => exact ⟨.nil,.nil,le_rfl,fun _ => .nil⟩
  | @cons x y z e p ih =>
    obtain ⟨q,hq,le,eq⟩ := ih
    by_cases h : x ∈ q.support
    · have l : G.cost (q.dropUntil x h) ≤ G.cost q := by
        have d := G.nonneg (q.takeUntil x h)
        have w := G.append (q.takeUntil x h) (q.dropUntil x h)
        rw [q.take_spec h] at w
        exact w.symm ▸ le_add_of_nonneg_left d
      have s : G.cost (q.dropUntil x h) < G.cost (.cons e p) :=
        (l.trans le).trans_lt (lt_add_of_pos_left _ (G.pos e))
      exact ⟨_,hq.dropUntil h,s.le,fun u => (s.not_ge u).elim⟩
    · by_cases k : x ∈ p.support
      · have l : G.cost (p.dropUntil x k) ≤ G.cost p := by
          have w := G.append (p.takeUntil x k) (p.dropUntil x k)
          rw [p.take_spec k] at w
          exact w.symm ▸ le_add_of_nonneg_left (G.nonneg _)
        by_cases t : G.cost q < G.cost p
        · refine ⟨.cons e q,?_,add_le_add_right le _,fun u => ?_⟩
          · simp [Walk.isPath_def,h,(Walk.isPath_def _).mp hq]
          · exact (t.not_ge (le_of_add_le_add_left u)).elim
        have hp := eq (le_of_not_gt t)
        have s : G.cost (p.dropUntil x k) < G.cost (.cons e p) :=
          l.trans_lt (lt_add_of_pos_left _ (G.pos e))
        exact ⟨_,hp.dropUntil k,s.le,fun u => (s.not_ge u).elim⟩
      refine ⟨.cons e q,?_,add_le_add_right le _,fun u => ?_⟩
      · simp [Walk.isPath_def,h,(Walk.isPath_def _).mp hq]
      · simp [Walk.isPath_def,k,(Walk.isPath_def _).mp (eq (le_of_add_le_add_left u))]

theorem minimum (h : G.Reachable r v) :
    ∃ p : G.graph.Walk r v, ∀ q : G.graph.Walk r v, G.cost p ≤ G.cost q := by
  let _ : Finite V := G.finite
  let _ := Fintype.ofFinite V
  let f (p : G.graph.Path r v) (i : Fin (Fintype.card V)) := p.val.support[i.val]?
  have inj : Function.Injective f := by
    intro p q e
    apply Subtype.ext
    apply Walk.support_injective
    apply List.ext_getElem?
    intro i
    by_cases a : i < Fintype.card V
    · exact congrFun e ⟨i,a⟩
    · have bound (t : G.graph.Path r v) : t.val.support.length ≤ i := by
        rw [Walk.length_support]; have := t.prop.length_lt; omega
      rw [List.getElem?_eq_none (bound p),List.getElem?_eq_none (bound q)]
  let _ := Fintype.ofInjective _ inj
  obtain ⟨w⟩ := h
  obtain ⟨p,hp,_⟩ := G.simple w
  obtain ⟨q,_,small⟩ := exists_min_image univ (fun x : G.graph.Path r v => G.cost x.val)
    ⟨⟨p,hp⟩,mem_univ _⟩
  refine ⟨q.val,fun t => ?_⟩
  obtain ⟨z,hz,l,_⟩ := G.simple t
  exact (small ⟨z,hz⟩ (mem_univ _)).trans l

def dist (r v : V) := if h : G.Reachable r v then G.cost (G.minimum h).choose else 0

theorem attain (h : G.Reachable r v) : ∃ p : G.graph.Walk r v, G.cost p = G.dist r v :=
  ⟨(G.minimum h).choose,by simp [dist,h]⟩

theorem below (p : G.graph.Walk r v) : G.dist r v ≤ G.cost p := by
  rw [dist,dite_eq_left (show G.Reachable r v from p.reachable)]
  exact (G.minimum p.reachable).choose_spec p

theorem shortest (p : G.graph.Walk r v) (h : G.cost p = G.dist r v) : p.IsPath := by
  obtain ⟨q,_,_,k⟩ := G.simple p
  exact k (h.trans_le (G.below q))

theorem zero (x : V) : G.dist x x = 0 := by
  obtain ⟨p,h⟩ := G.attain (show G.Reachable x x from .refl _)
  exact le_antisymm (G.below .nil) (h ▸ G.nonneg p)

theorem positive (h : G.Reachable a b) (ne : a ≠ b) : 0 < G.dist a b := by
  obtain ⟨p,hp⟩ := G.attain h
  rw [← hp]
  cases p with
  | nil => exact (ne rfl).elim
  | cons e p => exact add_pos_of_pos_of_nonneg (G.pos e) (G.nonneg p)

theorem triangle (h : G.Reachable a b) (k : G.Reachable b v) :
    G.dist a v ≤ G.dist a b + G.dist b v := by
  obtain ⟨p,hp⟩ := G.attain h
  obtain ⟨q,hq⟩ := G.attain k
  exact (G.below (p.append q)).trans_eq (by rw [G.append,hp,hq])

theorem step (h : G.Reachable r v) (ne : r ≠ v) :
    ∃ a, G.Adj r a ∧ G.dist r a + G.dist a v = G.dist r v ∧ G.Reachable a v := by
  obtain ⟨p,hp⟩ := G.attain h
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ a _ e q =>
    have l : G.dist r a ≤ G.w r a := by simpa [cost] using G.below (.cons e .nil)
    exact ⟨a,e,le_antisymm ((add_le_add l (G.below q)).trans_eq hp)
      (G.triangle e.reachable q.reachable),q.reachable⟩

end Net
variable {G H : Net V}
def Bet (G : Net V) (r a v : V) :=
  G.Reachable r a ∧ G.Reachable a v ∧ G.dist r a + G.dist a v = G.dist r v

theorem bet_path : Bet G r a v ↔ ∃ p : G.graph.Walk r v, p.IsPath ∧
    G.cost p = G.dist r v ∧ a ∈ p.support := by
  constructor
  · rintro ⟨h,k,e⟩
    obtain ⟨p,hp⟩ := G.attain h
    obtain ⟨q,hq⟩ := G.attain k
    have z : G.cost (p.append q) = G.dist r v := by rw [G.append,hp,hq,e]
    exact ⟨_,G.shortest _ z,z,(Walk.mem_support_append_iff _ _).mpr (.inl p.end_mem_support)⟩
  · rintro ⟨p,_,e,m⟩
    let q := p.takeUntil a m
    let t := p.dropUntil a m
    have k : G.cost q + G.cost t = G.dist r v := by rw [← G.append,p.take_spec m,e]
    exact ⟨q.reachable,t.reachable,le_antisymm ((add_le_add (G.below q) (G.below t)).trans_eq k)
      (G.triangle q.reachable t.reachable)⟩

@[simp] theorem endpoint : Bet G r r v ↔ G.Reachable r v := by
  simp [Bet,G.zero,Net.Reachable]

theorem Bet.last (h : G.Reachable r v) : Bet G r v v := by
  exact ⟨h,.refl _,by rw [G.zero,add_zero]⟩

theorem Bet.join (h : Bet G r a b) (k : Bet G r b v) : Bet G r a v ∧ Bet G a b v := by
  have t := G.triangle h.2.1 k.2.1
  have s := G.triangle h.1 (h.2.1.trans k.2.1)
  have e : G.dist r a + (G.dist a b + G.dist b v) = G.dist r v := by
    rw [← add_assoc,h.2.2,k.2.2]
  have z := le_antisymm ((add_le_add_right t (G.dist r a)).trans_eq e) s
  exact ⟨⟨h.1,h.2.1.trans k.2.1,z⟩,⟨h.2.1,k.2.1,add_left_cancel (e.trans z.symm)⟩⟩

theorem Bet.insert (h : Bet G r a v) (k : Bet G a b v) : Bet G r b v ∧ Bet G r a b := by
  have t := G.triangle h.1 k.1
  have s := G.triangle (h.1.trans k.1) k.2.1
  have e : G.dist r a + G.dist a b + G.dist b v = G.dist r v := by
    rw [add_assoc,k.2.2,h.2.2]
  have z := le_antisymm ((add_le_add_left t (G.dist b v)).trans_eq e) s
  exact ⟨⟨h.1.trans k.1,k.2.1,z⟩,⟨h.1,k.1,add_right_cancel (e.trans z.symm)⟩⟩

theorem Bet.strict (h : Bet G r a v) (ne : a ≠ v) : G.dist r a < G.dist r v :=
  (lt_add_of_pos_right _ (G.positive h.2.1 ne)).trans_eq h.2.2

structure Star (G : Net V) (r : V) (X : Finset V) : Prop where
  root : r ∈ X
  reach : ∀ {v}, v ∈ X → G.Reachable r v
  closed : ∀ {u v}, v ∈ X → Bet G r u v → u ∈ X

def desc (G : Net V) (r : V) (X : Finset V) (a : V) := X.filter (Bet G r a)
variable {X : Finset V}
@[simp] theorem mem_desc : v ∈ desc G r X a ↔ v ∈ X ∧ Bet G r a v := mem_filter

/-- An observable cover. Tight edges tied with longer paths can be omitted. -/
def Parent (G : Net V) (r a v : V) := a ≠ v ∧ Bet G r a v ∧
  ∀ z, Bet G a z v → z = a ∨ z = v

theorem Parent.edge (p : Parent G r a v) :
    G.Adj a v ∧ G.dist r a + G.w a v = G.dist r v := by
  obtain ⟨q,hq⟩ := G.attain p.2.1.2.1
  obtain ⟨ne,h,cover⟩ := p
  have path := G.shortest q hq
  cases q with
  | nil => exact (ne rfl).elim
  | @cons _ x _ e q =>
    have c := cover x (bet_path.mpr ⟨_,path,hq,by simp⟩)
    rcases c with c|rfl
    · exact (e.ne c.symm).elim
    · have eq : G.w a x = G.dist a x := le_antisymm
        ((le_add_of_nonneg_right (G.nonneg q)).trans_eq hq) (by simpa [Net.cost] using G.below (.cons e .nil))
      exact ⟨e,by rw [eq,h.2.2]⟩

theorem Star.parent (S : Star G r X) (hv : v ∈ X) (n : v ≠ r) :
    ∃ a ∈ X, Parent G r a v := by
  let A := X.filter fun a => a ≠ v ∧ Bet G r a v
  obtain ⟨a,m,mx⟩ := exists_max_image A (G.dist r)
    ⟨r,mem_filter.mpr ⟨S.root,Ne.symm n,endpoint.mpr (S.reach hv)⟩⟩
  obtain ⟨ha,ne,p⟩ := mem_filter.mp m
  refine ⟨a,ha,ne,p,fun z q => ?_⟩
  by_cases b : z = v
  · exact .inr b
  obtain ⟨f,g⟩ := p.insert q
  exact Or.inl (by_contra fun k => (g.strict (Ne.symm k)).not_ge
    (mx z (mem_filter.mpr ⟨S.closed hv f,b,f⟩)))
end
end Oracle.Weighted
