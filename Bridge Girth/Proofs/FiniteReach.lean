import FiniteScope
set_option autoImplicit false
namespace Bridge.Clean.FiniteScope
open Wing.Option Strong
variable {P Q V W : Type} {E : Edge P V} {A : P → P → Prop}
    {F : Edge Q W} {k m n p T : Nat} {o : Bool}

/-- A path or vertex split maps children to parents. A deletion just restricts
the available forward pairs. The order predicate on children uses only the
old parent tags. No intermediate row or vertex budget is imposed. -/
inductive ReachesBridge (k : Nat) : {P V : Type} → Edge P V → (P → P → Prop) → Prop
| now {P V : Type} {E : Edge P V} {A : P → P → Prop} :
    (¬ Free E A k) → ReachesBridge k E A
| move {P Q V W : Type} {E : Edge P V} {A : P → P → Prop} {F : Edge Q W}
    {f : Q → P} {g : W → V} :
    Orders E → Refinement E A F (fun q u => A (f q) (f u)) f g →
    ReachesBridge k F (fun q u => A (f q) (f u)) → ReachesBridge k E A

theorem closed (r : ReachesBridge k E A) : ¬ Excludes E A k := by
  induction r with
  | now bad => exact fun e => bad (ordinary e)
  | move a ref _ ih => exact fun e => ih (inheritTest a ref e)

theorem exactTest (a : Orders E) : (¬ ReachesBridge k E A) ↔ Excludes E A k := by
  refine ⟨?_,fun e r => closed r e⟩
  intro safe t l u j p w
  have z : HasWalk E (only A t) l :=
    ⟨t,u,j,w.pos,w.river,w.step,fun i h => ⟨w.prior i h,rfl⟩,w.diff⟩
  obtain ⟨i,b,⟨s,x,y,z⟩,short⟩ := z.shortest
  have eq := (z.prior 0 z.pos).2
  subst s
  have ref := pieceRefinement a z short
  have bad := pieceWitness a z short
  apply safe
  apply ReachesBridge.move (f:=Prod.fst) (g:=id) (F:=Strong.pieces t i x y) a
    ⟨ref.maps,fun _ _ h _ => h,ref.blocks⟩
  apply ReachesBridge.now
  intro h
  exact h (by omega : i+1≤k) (r:=(t,0)) (v:=x) (e:=fun j => (y j,i-j))
    ⟨⟨bad.pos,bad.river,bad.step,fun j e => (z.prior j e).1,bad.diff⟩,bad.nodes,bad.paths⟩

def Starting (o : Bool) (n p k T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (vs : List V), Mode o A ∧ Data E s ps vs ∧ ¬ReachesBridge k E A ∧
    vs.length=n ∧ ps.length=p ∧ s.length=T

theorem original : Starting o n p k T ↔ SystemAt o n p k T := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,m,d,e,w,r,t⟩
    exact ⟨_,_,_,_,_,_,_,m,d,(exactTest d.sys.orders).mp e,w,r,t⟩
  rintro ⟨_,_,_,_,_,_,_,m,d,e,w,r,t⟩
  exact ⟨_,_,_,_,_,_,_,m,d,(exactTest d.sys.orders).mpr e,w,r,t⟩

theorem extremal (hn : 0<n) (hp : 0<p) (o : Bool) (k : Nat) :
    ∃ T, Starting o n p k T ∧ (∀ U, Starting o n p k U → U≤T) ∧
      Ready o n p k T ∧ Sourced o n p k T := by
  obtain ⟨T,⟨h,top⟩,c⟩ := lemma10_67 hn hp o k
  exact ⟨T,original.mpr h,fun U a => top U (original.mp a),c⟩
end Bridge.Clean.FiniteScope
