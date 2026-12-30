import NetworkBoth
set_option autoImplicit false
namespace Bridge.Clean.FiniteScope
open Wing.Option
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {o : Bool}
    {s : Rows P V} {ps : List P} {vs : List V} {n p T b k : Nat}

abbrev SystemAt := Candidate
def Optimal (o : Bool) (n p k T : Nat) :=
  SystemAt o n p k T ∧ ∀ U, SystemAt o n p k U → U≤T

theorem lemma75 (d : Data E s ps vs) (mo : Mode o A) (pos : 0<s.length)
    (dense : max vs.length ps.length≤s.length) (h : Excludes E A (b-1)) :
    Ready o vs.length ps.length (b-1) s.length ∧ max vs.length ps.length≤s.length :=
  ⟨cleanTest d mo pos h,dense⟩

theorem lemma77 (d : Data E s ps vs) (mo : Mode o A) (pos : 0<s.length)
    (dense : max vs.length ps.length≤s.length) (h : Excludes E A (b-1)) :
    Sourced o vs.length ps.length (b-1) s.length :=
  sourceTest pos (Nat.max_le.mp dense).1 (Nat.max_le.mp dense).2 (cleanTest d mo pos h)

theorem lemma10_67 (hn : 0<n) (hp : 0<p) (o : Bool) (k : Nat) :
    ∃ T, Optimal o n p k T ∧ Ready o n p k T ∧ Sourced o n p k T := by
  obtain ⟨u,a,b,c⟩ := proposed o n p k hn hp
  exact ⟨u,⟨a,b⟩,c⟩

theorem unchanged (hk : k≤3) : SystemAt o n p k T ↔ Feasible o n p k T := by
  refine ⟨feasible,?_⟩
  rintro ⟨_,_,_,_,_,_,_,mo,d,h,a,b,c⟩
  exact ⟨_,_,_,_,_,_,_,mo,d,small d.sys.orders h hk,b,a,c⟩

theorem ordinaryAll (a : Offline.Admits n p T) (k : Nat) : SystemAt false n p k T := by
  obtain ⟨_,_,_,_,_,_,_,d,_,_,q,u,v,w⟩ := a
  refine ⟨_,_,_,All,_,_,_,rfl,d,?_,u,v,w⟩
  intro r m x e _ h
  exact Strong.fromWalk (A:=(· ≠ ·)) (r:=r) (v:=x) (e:=e) (m:=m)
    ⟨h.pos,h.river,h.step,h.diff,h.diff⟩ (fun {_ _} step => q step)

theorem orderedAll (a : Strong.Admits n p T) (k : Nat) : SystemAt true n p k T := by
  obtain ⟨_,_,_,_,_,_,_,d,o,_,q,u,v,w⟩ := a
  refine ⟨_,_,_,_,_,_,_,o,d,?_,u,v,w⟩
  intro r m x e _ h
  exact Strong.fromWalk h (fun {_ _} step => (Strong.splitIff d.sys.orders o).mp q step)

theorem monotone {l : Nat} (le : k≤l) (a : SystemAt o n p l T) : SystemAt o n p k T := by
  obtain ⟨_,_,_,_,_,_,_,m,d,h,x,y,z⟩ := a
  exact ⟨_,_,_,_,_,_,_,m,d,fun _ _ _ _ i => h (Nat.le_trans i le),x,y,z⟩

theorem theorem8_14 (hn : 0<n) (hp : 0<p) (a : SystemAt false n p 4 T) :
    Sampling.Result n p T := Sampling.theorem14 hn hp (feasible a)
end Bridge.Clean.FiniteScope
