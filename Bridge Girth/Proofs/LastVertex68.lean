import PathsGap
set_option autoImplicit false
namespace Bridge.Clean.Paths
open Offline Flow
open scoped Classical
variable {V : Type} {G Y : V → V → Prop} {x y z : V}
    {d : V × V} {b n p k N T K : Nat} {l : List (V × V)}
open Origin Hop Hop.Core
variable {P : Type} {s : Rows P V} {ps : List P} {vs xs : List V}
    {E : Edge P V} {r h : P} {m D H : Nat}

def Exit (E : Edge P V) (s : Rows P V) (r : P) (y : V) :=
  inc s r y ∧ ∀ z, inc s r z → ix E s r z ≤ ix E s r y

theorem begins (f : First E s xs) (i : x∈xs) (u : inc s r x) (j : inc s r y) :
    x=y ∨ E r x y := by
  obtain ⟨w,_,_,e,z⟩ := f (r,y) j
  have h := z (r,x) u rfl i
  subst w
  exact e.2.imp (fun a => (Prod.mk.inj a).2) id

theorem disjoint (a : Absolute E) (f : First E s xs) (i : x∈xs)
    (u : inc s r x) (v : inc s h x) (n : r≠h) (b : inc s r y) (c : inc s h y) : y=x := by
  apply Classical.byContradiction
  intro ne
  exact a ((begins f i u b).resolve_left (Ne.symm ne))
    (.step .same (Ne.symm n) ((begins f i v c).resolve_left (Ne.symm ne)))

theorem supply (d : Data E s ps vs) (f : First E s xs) (i : x∈xs) (u : inc s r x) :
    ∃ y m, Exit E s r y ∧ Travel (unionNet E) x y m := by
  let L := select vs (inc s r)
  have hx : x∈L := sel.mpr ⟨d.col _ u,u⟩
  obtain ⟨_,_,z,l,e⟩ := ends L (ix E s r) (List.ne_nil_of_mem hx)
  have j := (sel.mp l).2
  have t : Exit E s r z := ⟨j,fun y b => (e _ (sel.mpr ⟨d.col _ b,b⟩)).2⟩
  rcases begins f i u j with rfl|h
  · exact ⟨_,0,t,.nil _⟩
  obtain ⟨m,w⟩ := Offline.segment d h
  exact ⟨_,m,t,w⟩

theorem fullLength (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (f : First E s xs) (i : x∈xs) (u : inc s r x) (e : Exit E s r y)
    (w : Travel (unionNet E) x y m) :
    Travel (NextEdge E r) x y m ∧ mass s Prod.fst r≤m+1 := by
  obtain ⟨v,t⟩ := Offline.fixed d a g u e.1 w
  refine ⟨v,?_⟩
  have lo : ∀ z, inc s r z → ix E s r x ≤ ix E s r z := by
    intro z j
    rcases begins f i u j with h|h
    · rw [h];exact Nat.le_refl _
    exact Nat.le_of_lt (d.rise h)
  rw [← Sampling.dim d,← List.length_range (n:=m+1)]
  apply cardMap (f:=fun z => ix E s r z - ix E s r x) (sub.nodup d.vertices)
  · intro z j
    have := e.2 _ (sel.mp j).2
    exact List.mem_range.mpr (by omega)
  intro z j b k eq
  have h := (sel.mp j).2
  have l := (sel.mp k).2
  have := lo _ h
  have := lo _ l
  apply Classical.byContradiction
  intro ne
  rcases d.sys.total h l ne with o|o <;> have := d.rise o <;> omega
end Bridge.Clean.Paths
