import OriginProduct
set_option autoImplicit false
namespace Bridge.Clean.Origin.Display
open Hop Hop.Core Distance.Online Offline
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
  {ps : List P} {vs : List V} {n p T k l U : Nat} {r q t : P} {x y z : V}

theorem monotonicity {o : Bool} (h : k≤l) (a : Maximum o n p k T)
    (b : Maximum o n p l U) : U≤T := by
  apply a.2
  obtain ⟨P,V,E,A,s,ps,vs,m,d,f,j⟩ := b.1
  exact ⟨P,V,E,A,s,ps,vs,m,d,fun _ _ _ _ i => f (Nat.le_trans i h),j⟩

theorem corollary82 (b : Maximum false n p 3 T) : T≤3*Fan.rs n + 2*p := by
  obtain ⟨_,_,_,_,_,_,_,h,d,f,rfl,rfl,rfl⟩ := b.1
  change _=All at h
  rw [h] at f
  exact Fan.rowBound d f (by decide)

theorem noFour (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (rq : r≠q) (xy : x≠y) (i : inc s r x) (j : inc s r y)
    (u : inc s q x) (w : inc s q y) : False := by
  obtain ⟨rank,up⟩ := g
  rcases d.sys.total i j xy with h|h <;> rcases d.sys.total u w xy with e|e
  · exact a h (.step .same rq.symm e)
  · exact Nat.lt_asymm (up h) (up e)
  · exact Nat.lt_asymm (up h) (up e)
  exact a h (.step .same rq.symm e)

theorem noSix (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (rq : r≠q) (rt : r≠t) (qt : q≠t) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (rx : inc s r x) (ry : inc s r y) (qy : inc s q y) (qz : inc s q z)
    (tx : inc s t x) (tz : inc s t z) : False := by
  obtain ⟨rank,up⟩ := g
  rcases d.sys.total rx ry xy with i|i <;>
    rcases d.sys.total qy qz yz with j|j <;>
      rcases d.sys.total tx tz xz with u|u
  · exact a u (.step (.step .same rt i) qt j)
  · exact Nat.lt_asymm (Nat.lt_trans (up i) (up j)) (up u)
  · exact a i (.step (.step .same rt.symm u) rq.symm j)
  · exact a j (.step (.step .same qt.symm u) rq i)
  · exact a j (.step (.step .same rq i) qt.symm u)
  · exact a i (.step (.step .same rq.symm j) rt.symm u)
  · exact Nat.lt_asymm (Nat.lt_trans (up j) (up i)) (up u)
  exact a u (.step (.step .same qt j) rt i)

def dual (s : Rows P V) (A : P → P → Prop) : Edge V P :=
  fun x r q => inc s r x ∧ inc s q x ∧ A r q

theorem transpose (d : Data E s ps vs) (o : Strict A) :
    Data (dual s A) (s.map Prod.swap) vs ps := by
  have f : ∀ x r, inc (s.map Prod.swap) x r ↔ inc s r x := by
    intro x r
    constructor
    · intro m
      obtain ⟨⟨r',x'⟩,i,e⟩ := List.mem_map.mp m
      simp at e
      simpa [inc,e.1,e.2] using i
    exact fun m => List.mem_map.mpr ⟨_,m,rfl⟩
  refine ⟨⟨fun h => o.irr _ h.2.2,fun i j => ⟨i.1,j.2.1,o.trans _ _ _ i.2.2 j.2.2⟩,
    fun h => ⟨(f _ _).mpr h.1,(f _ _).mpr h.2.1⟩,?_⟩,
    mapDistinct d.nd (fun _ _ _ _ e => by simpa using congrArg Prod.swap e),
    d.vertices,d.labels,fun z m => d.col (_,_) ((f _ _).mp m),
    fun z m => d.row (_,_) ((f _ _).mp m)⟩
  intro x r q i j ne
  rcases o.total r q ne with h|h
  · exact .inl ⟨(f _ _).mp i,(f _ _).mp j,h⟩
  exact .inr ⟨(f _ _).mp j,(f _ _).mp i,h⟩

theorem transposeFree (d : Data E s ps vs) (a : Absolute E) (g : DAG E) :
    Free (dual s A) All 3 := by
  intro z m v e small w
  have pos := w.pos
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · have i := w.step 0 (by decide)
    exact noFour d a g (w.nodes 0 1 (by decide) (by decide)) (w.diff 0 (by decide))
      i.1 w.river.1 i.2.1 w.river.2.1
  have i := w.step 0 (by decide)
  have j := w.step 1 (by decide)
  exact noSix d a g (w.nodes 1 2 (by decide) (by decide))
    (w.nodes 0 1 (by decide) (by decide)).symm (w.nodes 0 2 (by decide) (by decide)).symm
    (w.paths 0 1 (by decide) (by decide)) (w.diff 0 (by decide)) (w.diff 1 (by decide))
    i.2.1 j.1 j.2.1 w.river.2.1 i.1 w.river.1

theorem theorem27 (hn : 0<n) (hp : 0<p) (b : OrdinaryInfinity n p T) :
    T ≤ 6*Fan.rs p + 4*n := by
  obtain ⟨j,⟨_,_,_,_,s,ps,vs,d,o,_,dag,f,rfl,rfl,rfl⟩,_,_,_,big⟩ := chooseDag hn hp b
  have le := Fan.rowBound (transpose d o) (transposeFree d (Strong.Compare.dagAbsolute d f dag) dag)
    (by decide)
  rw [List.length_map] at le
  omega

end Bridge.Clean.Origin.Display
