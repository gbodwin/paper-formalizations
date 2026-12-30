import FiberCount
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


inductive Road (E : Edge P V) (f : V → V) : List P → List V → V → V → Prop where
  | stay {x y : V} : f x=f y → Road E f [] [] x y
  | go {x y z u : V} {r : P} {l : List P} {c : List V} : f x=f u → E r u y → Road E f l c y z →
      Road E f (r::l) (f x::c) x z

theorem Road.len (h : Road E f l c x y) : c.length=l.length := by
  induction h <;> simp_all

theorem Road.start (h : Road E f l c x y) : f x ∈ c ++ [f y] := by
  cases h with
  | stay a => simp [a]
  | go => simp

theorem Road.left (h : Road E f l c x y) (e : f z=f x) : Road E f l c z y := by
  cases h with
  | stay a => exact .stay (e.trans a)
  | go a b t => rw [← e]; exact .go (e.trans a) b t

theorem Road.plus (a : Road E f l c x y) (b : Road E f t g y z) :
    Road E f (l++t) (c++g) x z := by
  induction a with
  | stay e => exact b.left e
  | go eq e _ ih => exact .go eq e (ih b)

theorem Road.right (a : Road E f l c x y) (e : f y=f z) : Road E f l c x z := by
  simpa using a.plus (Road.stay e)

theorem Road.split (a : Road E f l (c++g) x y) :
    ∃ z i j, l=i++j ∧ Road E f i c x z ∧ Road E f j g z y := by
  induction c generalizing x l with
  | nil => exact ⟨x,[],l,rfl,.stay rfl,a⟩
  | cons w c ih =>
    cases a with
    | go eq e t =>
      obtain ⟨z,i,j,rfl,b,d⟩ := ih t
      exact ⟨z,_::i,j,rfl,.go eq e b,d⟩

theorem Road.toPoint (a : Road E f l c x y) (m : f z ∈ c++[f y]) :
    ∃ i j d h, l=i++j ∧ c=d++h ∧ Road E f i d x z ∧ Road E f j h z y ∧
      (h≠[] → f z ∈ h) := by
  rcases List.mem_append.mp m with g|g
  · obtain ⟨d,h,rfl⟩ := List.append_of_mem g
    obtain ⟨u,i,j,rfl,b,t⟩ := a.split
    have eq : f u=f z := by generalize es : f z = k at t ⊢; cases t; rfl
    exact ⟨_,_,_,_,rfl,rfl,b.right eq,t.left eq.symm,by simp⟩
  have eq := List.mem_singleton.mp g
  exact ⟨l,[],c,[],by simp,by simp,a.right eq.symm,.stay eq,by simp⟩

theorem Road.takeEdge (a : Road E f l c x y) (m : r ∈ l) :
    ∃ i j d h u v, l=i++r::j ∧ c=d++f u::h ∧
      Road E f i d x u ∧ E r u v ∧ Road E f j h v y := by
  induction a with
  | stay => contradiction
  | go eq e t ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨[],_,[],_,_,_,rfl,by simp [eq],.stay eq,e,t⟩
    obtain ⟨i,j,d,h,u,v,rfl,rfl,p,g,w⟩ := ih m
    exact ⟨_::i,_,_::d,_,_,_,rfl,rfl,.go eq e p,g,w⟩

end Bridge.Clean.Hop.Core
