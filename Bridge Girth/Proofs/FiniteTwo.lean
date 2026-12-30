import FiniteBoth
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}

theorem cutoffTwo : Starting false n p 2 T ↔ Starting true n p 2 T := by
  rw [FiniteScope.original,FiniteScope.original]
  refine ⟨inclusion,?_⟩
  rintro ⟨P,V,E,A,s,ps,vs,mo,d,h,a,b,c⟩
  change Strict A at mo
  refine ⟨_,_,_,All,_,_,_,rfl,d,?_,a,b,c⟩
  intro r m v e q w
  have := w.pos
  have t : m=1 := by omega
  subst m
  have y := w.diff 0 w.pos
  rcases mo.total _ _ y with l|l
  · exact h (r:=r) (v:=v) (e:=e) q
      ⟨w.pos,w.river,w.step,fun i j => by rw [show i=0 by omega];exact l,w.diff⟩
  exact h (r:=e 0) (v:=v) (e:=fun _ => r) q
    ⟨w.pos,w.step 0 w.pos,fun i j => by rw [show i=0 by omega];exact w.river,fun _ _ => l,
      fun _ _ => Ne.symm y⟩

theorem both (f : Optimal false n p 2 a) (g : Optimal true n p 2 b) : a=b :=
  Nat.le_antisymm (g.2 _ (inclusion f.1))
    (f.2 _ (FiniteScope.original.mp (cutoffTwo.mpr (FiniteScope.original.mpr g.1))))

theorem baseline (hn : 0<n) (hp : 0<p) (f : Optimal o n p k T) : n+p≤2*T := by
  obtain ⟨u,v,w⟩ := Offline.base hn hp
  have z := Offline.fromDAG v
  obtain ⟨_,_,_,_,_,_,_,D,_,h,_,e,r,t⟩ := z
  have q := Origin.labels D h
  rw [r,t] at q
  have cap : SystemAt o n p k u := by
    cases o
    · exact ordinaryAll (Offline.fromDAG v) k
    exact orderedAll (Offline.dominates (k:=k) (Offline.fromDAG v)).1 k
  have := f.2 _ cap
  omega
end Bridge.Clean.Budget
