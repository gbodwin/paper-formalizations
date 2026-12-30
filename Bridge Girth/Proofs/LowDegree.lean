import RichPairs
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}

theorem orderedList (o : Strict A) (ps : List P) (nd : ps.Nodup) :
    ∃ l, List.Perm l ps ∧ l.Pairwise A := by
  classical
  let le := fun x y => decide (x=y ∨ A x y)
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    rintro a b c (rfl|h) (rfl|f)
    · exact .inl rfl
    · exact .inr f
    · exact .inr h
    exact .inr (o.trans _ _ _ h f)
  have to' : ∀ a b, (le a b || le b a) = true := by
    simp only [Bool.or_eq_true,le,decide_eq_true_eq]
    intro a b
    by_cases h : a=b
    · exact .inl (.inl h)
    exact (o.total _ _ h).elim (fun e => .inl (.inr e)) (fun e => .inr (.inr e))
  have p := List.mergeSort_perm ps le
  have n := p.nodup_iff.mpr nd
  have f := List.pairwise_mergeSort tr to' ps
  refine ⟨_,p,List.pairwise_iff_getElem.mpr ?_⟩
  intro i j a b h
  have w := List.pairwise_iff_getElem.mp f i j a b h
  simp only [le,decide_eq_true_eq] at w
  exact w.resolve_left (List.pairwise_iff_getElem.mp n i j a b h)

theorem chop {l : List P} (h : d ≤ l.length) :
    ∃ u v, l = u++v ∧ u.length=d ∧ l.length=d+v.length :=
  ⟨l.take d,l.drop d,(List.take_append_drop _ _).symm,by simp [h],by simp; omega⟩

theorem blocks {l : List P} (h : 9*d ≤ l.length) :
    ∃ Q U T C R, l=Q++(U++(T++(C++R))) ∧ l.length=Q.length+9*d ∧
      U.length=2*d ∧ T.length=2*d ∧ C.length=2*d ∧ R.length=3*d := by
  obtain ⟨Q,m,eq,e,f⟩ := chop (d := l.length-9*d) (Nat.sub_le _ _)
  obtain ⟨U,n,a,u,v⟩ := chop (l := m) (d := 2*d) (by omega)
  obtain ⟨T,o,b,t,w⟩ := chop (l := n) (d := 2*d) (by omega)
  obtain ⟨C,R,c,g,j⟩ := chop (l := o) (d := 2*d) (by omega)
  exact ⟨Q,U,T,C,R,by rw [eq,a,b,c],by omega,u,t,g,by omega⟩

noncomputable def toll (F : Levels s E A b h) (ps : List P) (x : V) (t : P) :=
  count ps (bad F x t) + count ps (fun q => bad F x q t)

noncomputable def low (F : Levels s E A b h) (ps : List P) (x : V) (d : Nat) :=
  select (col s ps x) (fun t => toll F ps x t < d)

theorem lost (F : Levels s E A b h) (ps : List P) (x : V) (d : Nat) :
    d*(col s ps x).length ≤ d*(low F ps x d).length + 2*B F ps x := by
  let S := select (col s ps x) (fun t => ¬ toll F ps x t < d)
  have e : (low F ps x d).length+S.length=(col s ps x).length :=
    part _ (fun t => toll F ps x t < d)
  have f : total S (fun _ => d) ≤ total ps (toll F ps x) := by
    apply Nat.le_trans _ (larger (f := toll F ps x) (show S.Sublist ps from sub.trans sub))
    apply mon; intro t m
    exact Nat.le_of_not_gt (sel.mp m).2
  have g : total ps (toll F ps x) = 2*B F ps x := by
    unfold toll B pairs
    simp only [← flags,add,Nat.two_mul]
    rw [swap ps ps (fun q t => flag (bad F x q t))]
  rw [Dye.const,g,Nat.mul_comm] at f
  rw [← e,Nat.mul_add]; omega

end Bridge.Clean.Time.Nest.Scale
