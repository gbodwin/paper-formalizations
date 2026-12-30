import OrdinaryFork
set_option autoImplicit false
namespace Bridge.Clean.Strong.Compare
open Time.Nest
variable {P V X Y : Type} {s t : Rows P V} {E : Edge P V} {ps : List P} {vs : List V}
  {k n p T L D : Nat}

abbrev Triple (P V : Type) := ((P × V) × (P × V)) × (P × V)
noncomputable def pivot (t : Rows P V) :=
  select (crossList t t) (fun z => z.2.2=z.1.2 ∧ z.2≠z.1)
noncomputable def triples (t : Rows P V) :=
  select (crossList (pivot t) t) (fun z => z.2.1=z.1.1.1 ∧ z.2≠z.1.1)

theorem inCross {l : List X} {w : List Y} {x : X} {y : Y} :
    (x,y)∈crossList l w ↔ x∈l ∧ y∈w := by simp [crossList]

theorem countLower (nd : t.Nodup)
    (row : ∀ i∈t, L < mass t Prod.fst i.1)
    (col : ∀ i∈t, D < mass t Prod.snd i.2) :
    t.length*D*L ≤ (triples t).length := by
  have m : t.length*D ≤ (pivot t).length :=
    extend t t (fun i j => j.2=i.2 ∧ j≠i) D
      (fun x h => others Prod.snd nd x (col _ h))
  apply Nat.le_trans (Nat.mul_le_mul_right L m)
  apply extend (pivot t) t (fun i j => j.1=i.1.1 ∧ j≠i.1)
  intro i h
  exact others Prod.fst nd i.1 (row _ (inCross.mp (sel.mp h).1).1)

noncomputable def charge (E : Edge P V) (u : Triple P V) : (P × V) × Bool := by
  classical
  exact ((u.1.2.1,u.2.2),decide (E u.1.1.1 u.1.1.2 u.2.2))

theorem recover {q a r : P} {x w z : V}
    (h : (((q,x),(a,w)),(r,z))∈triples t) :
    w=x ∧ r=q ∧ Fork t a q x z := by
  obtain ⟨m,j,ne⟩ := sel.mp h
  obtain ⟨i,k⟩ := inCross.mp m
  obtain ⟨u,e,h'⟩ := sel.mp i
  obtain ⟨b,c⟩ := inCross.mp u
  change w=x at e
  change r=q at j
  subst w r
  exact ⟨rfl,rfl,c,b,k,fun g => h' (Prod.ext g rfl),fun g => ne (Prod.ext rfl g.symm)⟩

theorem chargeUnique (d : Data E s ps vs) (free : Free E All k) (hk : 3≤k)
    (lin : Linear E) (sub' : t ⊆ s) {u v : Triple P V}
    (i : u∈triples t) (j : v∈triples t) (h : charge E u=charge E v) : u=v := by
  classical
  obtain ⟨⟨⟨q,x⟩,⟨a,w⟩⟩,⟨q',z⟩⟩ := u
  obtain ⟨⟨⟨r,y⟩,⟨b,w'⟩⟩,⟨r',z'⟩⟩ := v
  obtain ⟨rfl,rfl,f⟩ := recover i
  obtain ⟨rfl,rfl,g⟩ := recover j
  obtain ⟨u,same⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
  have lift : ∀ {a q x z}, Fork t a q x z → Fork s a q x z :=
    fun {_ _ _ _} ⟨a,b,c,e,k⟩ => ⟨sub' a,sub' b,sub' c,e,k⟩
  obtain ⟨rfl,rfl⟩ := forkUnique d free hk lin (lift f) (lift g)
    (by simpa only [decide_eq_decide] using same)
  rfl

theorem countUpper (d : Data E s ps vs) (free : Free E All k) (hk : 3≤k)
    (lin : Linear E) (sub' : t.Sublist s) :
    (triples t).length ≤ 2*(ps.length*vs.length) := by
  let board := crossList ps vs
  let target := board.map (fun x => (x,true)) ++ board.map (fun x => (x,false))
  have size : target.length=2*(ps.length*vs.length) := by
    simp [target,board,crossList,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.two_mul]
  rw [← size]
  have nd := sub'.nodup d.nd
  have nd' : (pivot t).Nodup := sub.nodup (crossND nd nd)
  apply cardMap (f:=charge E) (sub.nodup (crossND nd' nd))
  · rintro ⟨⟨⟨q,x⟩,⟨a,w⟩⟩,⟨q',z⟩⟩ h
    obtain ⟨rfl,rfl,f⟩ := recover h
    have good : (a,z)∈board := inCross.mpr
      ⟨d.row _ (sub'.subset f.1),d.col _ (sub'.subset f.2.2.1)⟩
    unfold target charge
    simp
    by_cases m : E q' w z
    · exact .inl ⟨a,z,good,⟨rfl,rfl⟩,m⟩
    exact .inr ⟨a,z,good,⟨rfl,rfl⟩,m⟩
  exact fun _ i _ j e => chargeUnique d free hk lin sub'.subset i j e

end Bridge.Clean.Strong.Compare
