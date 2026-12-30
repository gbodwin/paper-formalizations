import OrdinaryImpact
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

/-- Ordinary infinite endpoint. -/
def Absolute (E : Edge P V) := Separated E (· ≠ ·)
def Closed (E : Edge P V) :=
  ∀ {Q W : Type} {F : Edge Q W} {f : Q → P} {g : W → V},
    Refinement E (· ≠ ·) F All f g → ∀ k, Free F All k

theorem route (o : Orders E) {x y : V} {r : P} (a : E r x y)
    (h : Prior E (· ≠ ·) r x y) : ∃ m v e, Walk E (· ≠ ·) r m v e := by
  obtain ⟨m,v,e,b,c,u⟩ := sequence h
  refine ⟨m,v,e,?_,by rw [b,c];exact a,fun i t => (u i t).2,
    fun i t => (u i t).1,fun i t => (u i t).1⟩
  by_cases hm : m=0
  · subst m; rw [b] at c; subst y; exact False.elim (o.irr a)
  omega

theorem equivalence (o : Orders E) : Closed E ↔ Absolute E := by
  constructor
  · intro c r x y a h
    obtain ⟨_,_,_,w⟩ := route o a h
    obtain ⟨l,_,_,b,mn⟩ := Strong.shortestAt w
    have j := Strong.pieceRefinement o b mn
    have i := Strong.pieceWitness o b mn
    exact c (F:=Strong.pieces _ _ _ _) (f:=Prod.fst) (g:=id)
      ⟨j.maps,fun _ _ _ ne => ne,j.blocks⟩ (l+1) (Nat.le_refl _)
      ⟨⟨i.pos,i.river,i.step,fun _ _ => trivial,i.diff⟩,i.nodes,i.paths⟩
  intro safe Q W F f g ref k r m v e _ w
  obtain ⟨_,_,_,_,a⟩ := Strong.trimParent o ref w.toWalk
  exact Strong.fromWalk a (fun {_ _} jump => safe jump)

theorem regularize (d : Data E s ps vs) (pos : 0<s.length) (a : Absolute E) :
    Strong.Cleaned s E (· ≠ ·) ps.length vs.length s.length := by
  apply Strong.solve (A:=(· ≠ ·)) d pos (Nat.le_refl _) (by omega) (fun _ _ _ ne => ne)
  intro F ref o r x y edge h
  obtain ⟨_,_,_,w⟩ := route o edge h
  obtain ⟨_,_,_,_,b⟩ := Strong.trimParent d.sys.orders ref w
  exact Strong.fromWalk b (fun {_ _} jump => a jump)

theorem order (o : Strict A) (a : Absolute E) : Separated E A := by
  intro r x y jump h
  apply a jump
  clear jump
  induction h with
  | same => exact .same
  | step _ lt z ih => exact .step ih (fun eq => o.irr _ (eq ▸ lt)) z

theorem weak (a : Absolute E) (k : Nat) : Free E All k := by
  intro r m v e _ w
  exact Strong.fromWalk (A:=(· ≠ ·)) (r:=r) (e:=e) (v:=v) (m:=m)
    ⟨w.pos,w.river,w.step,w.diff,w.diff⟩ (fun {_ _} jump => a jump)

def Admits (n p T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (vs : List V), Data E s ps vs ∧ Strict A ∧ Full s ps ∧
      Absolute E ∧ vs.length=n ∧ ps.length=p ∧ s.length=T

def Opt (n p T : Nat) :=
  Admits n p T ∧ ∀ j, Admits n p j → j ≤ T

theorem dominates (a : Admits n p T) : Strong.Admits n p T ∧ Feasible false n p k T := by
  obtain ⟨P,V,E,A,s,ps,vs,d,o,f,u,rfl,rfl,rfl⟩ := a
  exact ⟨⟨P,V,E,A,s,ps,vs,d,o,f,(Strong.splitIff d.sys.orders o).mpr (order o u),rfl,rfl,rfl⟩,
    ⟨P,V,E,All,s,ps,vs,rfl,d,weak u _,rfl,rfl,rfl⟩⟩

theorem fromDAG (a : Strong.Compare.OrdinaryDAG n p T) : Admits n p T := by
  obtain ⟨P,V,E,A,s,ps,vs,d,o,f,g,h,rfl,rfl,rfl⟩ := a
  exact ⟨P,V,E,A,s,ps,vs,d,o,f,Strong.Compare.dagAbsolute d h g,rfl,rfl,rfl⟩


theorem base (hn : 0<n) (hp : 0<p) : ∃ t, Strong.Compare.OrdinaryDAG n p t ∧ n≤t := by
  let l := (List.range n).map (Prod.mk 0)
  have m : ∀ r x, inc l r x ↔ r=0 ∧ x<n := by
    intro r x
    simp [inc,l,eq_comm,and_comm];grind
  have d : Data (line n) l (List.range p) (List.range n) := by
    refine ⟨⟨?_,?_,?_,?_⟩,mapDistinct List.nodup_range (fun _ _ _ _ e => (Prod.mk.inj e).2),
      List.nodup_range,List.nodup_range,?_,?_⟩
    · unfold line;intros;omega
    · unfold line;intros;omega
    · intro r x y h
      rw [m,m];unfold line at h;omega
    · intro r x y a b z
      rw [m] at a b;unfold line;omega
    · rintro ⟨r,x⟩ a;exact List.mem_range.mpr (by have := (m r x).mp a;dsimp;omega)
    · rintro ⟨r,x⟩ a;exact List.mem_range.mpr ((m r x).mp a).2
  obtain ⟨t,e,j,w⟩ := fill d (List.mem_range.mpr hn)
  have f : Free (line n) All p := by
    intro r i v q _ h
    exact h.diff 0 h.pos ((h.step 0 h.pos).1.trans h.river.1.symm)
  exact ⟨_,⟨_,_,_,_,_,_,_,e,Distance.Online.strict,j,⟨id,fun _ _ _ a => a.2.1⟩,
    f,List.length_range,List.length_range,rfl⟩,by simpa [l] using w⟩

theorem corollary42 (hn : 0<n) (hp : 0<p) (a : Admits n p T) :
    ∃ j, Strong.Compare.OrdinaryDAG n p j ∧ Admits n p j ∧ T≤2*j := by
  obtain ⟨b,l,w⟩ := base hn hp
  by_cases h : T≤2*b
  · exact ⟨_,l,fromDAG l,h⟩
  obtain ⟨P,V,E,A,s,ps,vs,d,o,_,u,rfl,rfl,rfl⟩ := a
  obtain ⟨K,g,_,t⟩ := dagKeep d o (order o u)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil vs (List.length_pos_iff.mp hn)
  obtain ⟨z,e,f,len⟩ := fill (d.filtered K) hx
  have new : Absolute (restrict E K) := by
    intro r v y jump walk
    apply u jump.1
    clear jump
    induction walk with
    | same => exact .same
    | step _ ne j ih => exact .step ih ne j.1
  have dag : Strong.Compare.OrdinaryDAG vs.length ps.length z.length :=
    ⟨P,V,_,A,z,ps,vs,e,o,f,g,weak new _,rfl,rfl,rfl⟩
  exact ⟨_,dag,fromDAG dag,by omega⟩

theorem existsOpt (hn : 0<n) (hp : 0<p) : ∃ T, Opt n p T := by
  obtain ⟨_,a,_⟩ := base hn hp
  have size : ∀ t, Admits n p t → t ≤ p*n := fun _ h => (dominates (k:=0) h).2.area
  obtain ⟨t,h,_,z⟩ := boundedMax (Admits n p) _ ⟨_,fromDAG a,size _ (fromDAG a)⟩
  exact ⟨t,h,fun i b => z _ b (size i b)⟩
end Bridge.Clean.Offline
