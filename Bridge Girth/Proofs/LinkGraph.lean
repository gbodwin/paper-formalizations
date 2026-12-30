import LinkUnit
set_option autoImplicit false
namespace Bridge.Clean.Distance.Link
open scoped Classical
open Hop
variable {P V R : Type} {s : Scale R} {G : Graph V} {vs : List V} {x y z : V}
  {b : R} {i j m k n p h c d T : Nat} {U : List (V × V)} {J : Arcs}
variable {N : Naming vs}

noncomputable def pool (vs : List V) (G : Graph V) :=
  select (square vs) (fun e => ∃ c, G e.1 e.2 c)

theorem poolMem (a : Valid G vs) {e : V × V} :
    e∈pool vs G ↔ ∃ c, G e.1 e.2 c := by
  refine ⟨fun h => (sel.mp h).2,?_⟩
  rintro ⟨c,i⟩
  exact sel.mpr ⟨squareMem.mpr ⟨(a.1 i).1,(a.1 i).2.1⟩,c,i⟩

noncomputable def lengthOf (G : Graph V) (e : V × V) :=
  if i : ∃ c, G e.1 e.2 c then i.choose else 0

theorem known (a : Valid G vs) {e : V × V} (i : G e.1 e.2 c) :
    lengthOf G e=c := by
  have g : ∃ c, G e.1 e.2 c := ⟨_,i⟩
  unfold lengthOf
  rw [dite_eq_left g]
  exact a.2 g.choose_spec i

noncomputable def price (N : Naming vs) (G : Graph V) (s : Scale R) (b : R) :=
  fun e => coins s b (lengthOf G (pair N.read e))

theorem tag (N : Naming vs) (a : Valid G vs) (s : Scale R) (b : R) (i : G x y c) :
    price N G s b (N.name x,N.name y)=coins s b c := by
  have m := a.1 i
  unfold price
  rw [show pair N.read (N.name x,N.name y)=(x,y) from N.back (x,y) m.1 m.2.1,
    known (e:=(x,y)) a i]

theorem priced (N : Naming vs) (a : Valid G vs) (u : DenseScale s) (g : ¬s.le b s.zero) :
    Positive (prices s (price N G s b)) ((pool vs G).map (pair N.name)) := by
  intro e i h
  obtain ⟨⟨x,y⟩,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨c,m⟩ := (poolMem a).mp j
  change s.le (s.add (price N G s b (N.name x,N.name y)) s.zero) s.zero at h
  rw [u.comm _ s.zero,s.left,tag N a s b m] at h
  exact Nat.not_le_of_lt (a.1 m).2.2.2 (reflect (j:=0) u g h)

theorem send (N : Naming vs) (a : Valid G vs) (s : Scale R) (b : R) (t : Trip G x y c m) :
    ∃ l, Path ((pool vs G).map (pair N.name)) (N.name x) (N.name y) l ∧
      cost s (price N G s b) l=coins s b c := by
  induction t with
  | stay => exact ⟨[],.nil _,rfl⟩
  | @go x z y i j m e _ ih =>
    obtain ⟨l,g,h⟩ := ih
    refine ⟨(N.name x,N.name z)::l,.step (List.mem_map.mpr
      ⟨(x,z),(poolMem a).mpr ⟨i,e⟩,rfl⟩) g,?_⟩
    change s.add (price N G s b (N.name x,N.name z)) (cost _ _ l) = _
    rw [tag N a s b e,h,add]

theorem readBack (a : Valid G vs) (s : Scale R) (b : R)
    (j : J.Sublist ((pool vs G).map (pair N.name))) {x y : Nat} {l : Arcs} (p : Path J x y l) :
    ∃ c m, Trip (fun x y r => G x y r ∧ (x,y)∈J.map (pair N.read))
      (N.read x) (N.read y) c m ∧ cost s (price N G s b) l = coins s b c := by
  induction p with
  | nil => exact ⟨0,0,.stay _,rfl⟩
  | @step x y z l i _ ih =>
    obtain ⟨c,m,t,k⟩ := ih
    obtain ⟨v,h,eq⟩ := List.mem_map.mp (j.subset i)
    obtain ⟨r,g⟩ := (poolMem a).mp h
    have w := a.1 g
    have vb := N.back v w.1 w.2.1
    rw [eq] at vb
    subst v
    refine ⟨r+c,m+1,.go ⟨g,List.mem_map.mpr ⟨_,i,rfl⟩⟩ t,?_⟩
    change s.add (coins s b (lengthOf G (pair N.read (x,y)))) (cost _ _ l)=_
    rw [known a g,k,add]

end Bridge.Clean.Distance.Link
