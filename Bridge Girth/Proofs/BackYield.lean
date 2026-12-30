import BackSplit
set_option autoImplicit false
namespace Bridge.Clean.Hop.Reverse
open Dye Core Time.Nest.Scale
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T w : Nat}
  {R : V → V → Prop} {f : P → V → Nat} {r q : P} {x y z : V} {l : List P}


def relabel (f : P → V → Nat) (z : P × V) := (branch f z,z.2)

def Uses (s : Rows P V) (f : P → V → Nat) (l : List (P × Nat)) :=
  ∀ z ∈ s, branch f z ∈ l

theorem copyData (D : Data E s ps vs) {a : List (P × Nat)} (fit : Uses s f a) :
    ∃ qs : List (P × Nat), qs.length ≤ a.length ∧
      Data (child E f) (s.map (relabel f)) qs vs := by
  obtain ⟨qs,nd,le,sub'⟩ := distinctCover a
  have mem : ∀ q x, inc (s.map (relabel f)) q x ↔ inc s q.1 x ∧ f q.1 x=q.2 := by
    rintro ⟨r,i⟩ x
    simp [inc,relabel,branch]; grind
  refine ⟨qs,le,
    ⟨?_,?_,?_,?_⟩,?_,nd,D.vertices,?_,?_⟩
  · exact fun h => D.sys.irr h.1
  · exact fun a b => ⟨D.sys.trans a.1 b.1,a.2.1,b.2.2⟩
  · intro q x y e
    obtain ⟨a,b⟩ := D.sys.support e.1
    exact ⟨(mem _ _).mpr ⟨a,e.2.1⟩,(mem _ _).mpr ⟨b,e.2.2⟩⟩
  · intro q x y h g ne
    obtain ⟨a,b⟩ := (mem _ _).mp h
    obtain ⟨c,e⟩ := (mem _ _).mp g
    exact (D.sys.total a c ne).imp (fun u => ⟨u,b,e⟩) (fun u => ⟨u,e,b⟩)
  · apply mapDistinct D.nd
    intro x _ y _ eq
    exact Prod.ext (congrArg (fun z => z.1.1) eq) (congrArg (fun z : (P × Nat) × V => z.2) eq)
  · intro z m
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
    exact sub' (fit _ h)
  intro z m
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
  exact D.col _ h

def Chains (E : Edge P V) (R : V → V → Prop) (s : Rows P V) (k : Nat) :=
  ∃ (f : P → V → Nat) (a : List (P × Nat)), a.length ≤ k ∧ Uses s f a ∧
    Follows (restrict E (inc s)) R f

theorem yieldChains (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (tr : Closed R) (ok : Forward E R) (ts : t.Sublist s) (h : Chains E R t k) :
    Yield vs.length k t.length := by
  obtain ⟨f,a,b,use,fit⟩ := h
  obtain ⟨qs,le,dt⟩ := copyData (D.subsetRows ts) use
  have sep := separated (D.subsetRows ts) o (fun j => (free j).restrictTo (inc t)) tr
    (fun _ _ _ e => ok e.1) fit
  exact ⟨_,_,_,_,_,_,_,dt,o.lift,sep,rfl,Nat.le_trans le b,by simp⟩

theorem chainCost (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (tr : Closed R) (ok : Forward E R) (ts : t.Sublist s) (h : Chains E R t k)
    (eh : EH vs.length p H) : t.length ≤ (H+1)*(p+k) := by
  obtain ⟨_,_,_,_,_,_,_,dt,a,sep,v,b,g⟩ := yieldChains D o free tr ok ts h
  rw [← v] at eh
  exact Nat.le_trans g (Nat.le_trans (weighted dt a sep eh) (Nat.mul_le_mul_left _ (by omega)))

end Bridge.Clean.Hop.Reverse
