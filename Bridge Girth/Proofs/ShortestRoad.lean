import Roads
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


def ShorterFree (E : Edge P V) (f : V → V) (l : List P) (x y : V) :=
  ∀ ⦃i d⦄, Road E f i d x y → i ⊆ l → l.length ≤ i.length

theorem minimize (a : Road E f l c x y) :
    ∃ i d, i ⊆ l ∧ Road E f i d x y ∧ ShorterFree E f i x y := by
  let ok := fun n => ∃ i d, i ⊆ l ∧ Road E f i d x y ∧ i.length=n
  obtain ⟨_,⟨i,d,s,t,rfl⟩,b⟩ := Cone.least ok _ ⟨l,c,List.Subset.refl _,a,rfl⟩
  exact ⟨i,d,s,t,fun j g r q => b _ ⟨_,_,List.Subset.trans q s,r,rfl⟩⟩

theorem shortTail (a : ShorterFree E f (r::l) x z)
    (e : f x=f u) (b : E r u y) : ShorterFree E f l y z := by
  intro i g t s
  exact Nat.le_of_succ_le_succ (a (.go e b t) (List.cons_subset_cons _ s))

theorem simpleRoad (a : Road E f l c x y) (small : ShorterFree E f l x y) :
    (c++[f y]).Nodup := by
  induction a with
  | stay => simp
  | @go x y z u r l c eq edge t ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (shortTail small eq edge)⟩
    intro m
    obtain ⟨i,j,d,h,rfl,_,_,b,_⟩ := t.toPoint m
    have a := small b (fun _ n => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr n)))
    simp only [List.length_cons,List.length_append] at a; omega

theorem Road.trim (a : Road E f l c x y) :
    ∃ i d, i.Sublist l ∧ d ⊆ c ∧ Road E f i d x y ∧ (d++[f y]).Nodup := by
  induction a with
  | stay e => exact ⟨[],[],List.Sublist.refl _,List.Subset.refl _,.stay e,by simp⟩
  | @go x y z u r l c eq edge t ih =>
    obtain ⟨i,d,s,b,w,nd⟩ := ih
    by_cases m : f x ∈ d++[f z]
    · obtain ⟨p,q,g,h,rfl,rfl,_,v,_⟩ := w.toPoint m
      exact ⟨_,_,((List.sublist_append_right _ _).trans s).cons _,
        fun _ n => List.mem_cons_of_mem _ (b (List.mem_append.mpr (.inr n))),v,
        (List.sublist_append_right g (h++[f z])).nodup (by simpa using nd)⟩
    exact ⟨_,_,s.cons_cons _,List.cons_subset_cons _ b,.go eq edge w,List.nodup_cons.mpr ⟨m,nd⟩⟩

def Span (E : Edge P V) (f : V → V) (l : List P) (c : List V) :=
  ∀ ⦃x y⦄, f x ∈ c → f y ∈ c →
    ∃ t g, t ⊆ l ∧ g ⊆ c ∧ Road E f t g x y ∧ t.Nodup ∧ (g++[f y]).Nodup

theorem ring (a : Road E f l c x x) (nd : l.Nodup) : Span E f l c := by
  intro y z m n
  obtain ⟨i,j,d,h,rfl,rfl,b,t,_⟩ := a.toPoint (List.mem_append.mpr (.inl m))
  have mm : f z ∈ (h++d)++[f y] := by exact List.mem_append.mpr (.inl (List.perm_append_comm.mem_iff.mp n))
  obtain ⟨p,q,g,k,eq,ec,w,_,_⟩ := (t.plus b).toPoint mm
  have rev : (j++i).Nodup := (List.perm_append_comm.nodup_iff).mp nd
  rw [eq] at rev
  obtain ⟨u,v,s,b',walk,ok⟩ := w.trim
  refine ⟨_,_,?_,?_,walk,s.nodup (List.nodup_append.mp rev).1,ok⟩
  · intro r mr
    have h : r ∈ j++i := eq.symm ▸ (List.mem_append.mpr (.inl (s.subset mr)))
    exact List.perm_append_comm.mem_iff.mp h
  intro r mr
  have h : r ∈ h++d := ec.symm ▸ (List.mem_append.mpr (.inl (b' mr)))
  exact List.perm_append_comm.mem_iff.mp h

end Bridge.Clean.Hop.Core
