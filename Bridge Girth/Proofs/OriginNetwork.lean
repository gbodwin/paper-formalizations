import OriginIndependent
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Hop Hop.Core Distance.Online Offline
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
  {ps : List P} {vs xs : List V} {n p R T k m : Nat} {r q : P} {x y u v : V}

/-- Nontrivial demands are exactly the pairs of distinct tips. Filtering
out singleton labels leaves at most the original label budget. -/
structure Certificate (E : Edge P V) (s : Rows P V) (ps : List P) (vs : List V) : Prop where
  data : Data E s ps vs
  dag : DAG E
  allTips : ∀ r∈ps, ∃ x y, Tips E s r x y
  distinct : ∀ ⦃r q x y⦄, Tips E s r x y → Tips E s q x y → x≠y → r=q
  uniqueTip : ∀ ⦃r x y u v⦄, Tips E s r x y → Tips E s r u v → x=u ∧ y=v
  serves : ∀ ⦃r x y⦄, Tips E s r x y → x≠y → ∃ m, Travel (unionNet E) x y m
  follows : ∀ ⦃r x y m⦄, Tips E s r x y → Travel (unionNet E) x y m →
    Travel (NextEdge E r) x y m
  deterministic : ∀ ⦃r x y z⦄, NextEdge E r x y → NextEdge E r x z → y=z
  disjoint : ∀ ⦃r q x y⦄, NextEdge E r x y → NextEdge E q x y → r=q
  needed : ∀ ⦃x y⦄, (x,y)∈net E vs → ∃ r∈ps, ∃ u v, Tips E s r u v ∧ u≠v ∧
    ∀ m (w : Nat → V), w 0=u → w m=v → (∀ i,i<m → unionNet E (w i) (w (i+1))) →
      ∃ i,i<m ∧ (w i,w (i+1))=(x,y)

theorem forward (t : Tips E s r x y) (ne : x≠y) : E r x y :=
  ((t.2.2 _ t.2.1).1).resolve_left ne

theorem cert (d : Data E s ps vs) (o : Strict A) (full : Full s ps)
    (a : Absolute E) (dag : DAG E) : Certificate E s ps vs := by
  refine ⟨d,dag,fun _ m => tips d full m,fun _ _ _ _ i j ne =>
    Hop.owner o (Offline.order o a) (forward i ne) (forward j ne),?_,
    fun _ _ _ t ne => Offline.segment d (forward t ne),
    fun _ _ _ _ t b => (fixed d a dag t.1 t.2.1 b).1,
    fun _ _ _ _ i j => uniqueNext d i j,
    fun _ _ _ _ i j => Hop.owner o (Offline.order o a) i.1 j.1,?_⟩
  · intro r x y u v t l
    constructor
    · rcases (t.2.2 _ l.1).1 with h|h
      · exact h
      exact ((l.2.2 _ t.1).1.resolve_right (fun j => d.sys.irr (d.sys.trans h j))).symm
    rcases (t.2.2 _ l.2.1).2 with h|h
    · exact h.symm
    exact (l.2.2 _ t.2.1).2.resolve_right (fun j => d.sys.irr (d.sys.trans h j))
  intro x y e
  obtain ⟨r,g⟩ := (arc d).mp e
  have mem := d.row _ (d.sys.support g.1).1
  obtain ⟨u,v,t⟩ := tips d full mem
  have uv : E r u v := by
    have l : E r u y := ((t.2.2 _ (d.sys.support g.1).1).1).elim
      (fun h => h.symm ▸ g.1) (fun h => d.sys.trans h g.1)
    exact ((t.2.2 _ (d.sys.support g.1).2).2).elim
      (fun h => h ▸ l) (fun h => d.sys.trans l h)
  exact ⟨_,mem,_,_,t,fun e => d.sys.irr (e ▸ uv),
    fun _ w i j b => forced d a g t ⟨w,i,j,b⟩ w i j b⟩

theorem lemma38 (hn : 2≤n) (hp : 0<p) (_fit : p≤n*n) (v : Value n p R) :
    ∃ (Q W : Type) (F : Edge Q W) (t : Rows Q W) (l : List Q) (w : List W),
      w.length=n ∧ l.length≤p ∧ Certificate F t l w ∧ (net F w).Nodup ∧
      R ≤ 5*(net F w).length := by
  obtain ⟨_,_,le,⟨_,_,_,_,s,l,w,d,o,g,dag,f,rfl,rfl,rfl⟩,big⟩ := largeDag hn hp v
  have a := Strong.Compare.dagAbsolute d f dag
  have := many d o a
  exact ⟨_,_,_,s,l,w,rfl,le,cert d o g a dag,sub.nodup (sqND d.vertices),by omega⟩

end Bridge.Clean.Origin
