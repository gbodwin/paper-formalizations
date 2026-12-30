import WingOption
set_option autoImplicit false
namespace Bridge.Clean.Wing.Option
open Origin
variable {P V : Type} {E : Edge P V} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat} {o : Bool}

def Ready (o : Bool) (n p k T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (vs : List V), Mode o A ∧ Data E s ps vs ∧ Excludes E A k ∧
    s.length≤T ∧ T≤16*s.length ∧ Regular s Prod.fst ps p T ∧ Regular s Prod.snd vs n T

def Sourced (o : Bool) (n p k T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop), ∃ s ps vs y h D,
    Mode o A ∧ Excludes E A k ∧ Origin.Result E s ps vs y n p T h D

theorem cleanTest (d : Data E s ps vs) (mo : Mode o A) (pos : 0<s.length)
    (h : Excludes E A k) : Ready o vs.length ps.length k s.length := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (List.length_pos_iff.mp pos)
  obtain ⟨rank,inj⟩ := ranking ps
  obtain ⟨t,l,r,ts,frac,L,R⟩ := both d.nd d.labels d.vertices
    (List.length_pos_of_mem (d.row x hx)) (List.length_pos_of_mem (d.col x hx))
    d.row d.col (rowSide d.sys) (colSide rank inj d.row) (Nat.le_refl _) (by omega)
  let f := tag s Prod.fst (along E) (width s.length ps.length)
  let g := tag s Prod.snd (across rank) (width s.length vs.length)
  have a : Lifted f g := ⟨fun _ => rfl,fun _ => rfl⟩
  let u := t.map (pair f g)
  have len : u.length=t.length := List.length_map _
  have el : Eligible u Prod.fst l ps.length s.length := Eligible.map L
  have er : Eligible u Prod.snd r vs.length s.length := Eligible.map R
  have bound : s.length≤16*u.length := by omega
  let B : P × Nat → P × Nat → Prop := if o then ordered A else All
  have mode : Mode o B := by cases o;exact rfl;exact Strict.lift mo
  have ok : Respect A B := by
    cases o
    · change A=All at mo;subst A;unfold Respect;intros;trivial
    exact respects _
  exact ⟨_,_,_,B,u,l,r,mode,
    ⟨a.system d.sys ts,mapDistinct (ts.nodup d.nd) (fun x _ y _ => a.inject x y),
      el.nd,er.nd,el.cover,er.cover⟩,
    inheritTest d.sys.orders (liftRef d.sys ts _ a.col ok) h,
    Nat.le_trans (Nat.le_of_eq len) ts.length_le,bound,el.regular pos bound,er.regular pos bound⟩

theorem sourceTest (pos : 0<T) (nt : n≤T) (pt : p≤T)
    (ok : Ready o n p k T) : Sourced o n p k T := by
  obtain ⟨_,_,_,_,_,_,_,mo,d,f,hi,lo,a,b⟩ := ok
  obtain ⟨t,l,w,y,h,D,_,z⟩ := Origin.core d pos nt pt hi lo a b
  refine ⟨_,_,_,_,t,l,w,y,h,D,mo,?_,z⟩
  intro r m v e price g
  exact f price (r:=r) (v:=v) (e:=e)
    ⟨g.pos,g.river.1,fun i a => (g.step i a).1,g.prior,g.diff⟩

def Candidate (o : Bool) (n p k T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (vs : List V), Mode o A ∧ Data E s ps vs ∧ Excludes E A k ∧
    vs.length=n ∧ ps.length=p ∧ s.length=T

theorem candidate (D : Data E s ps vs) (mo : Mode o A) (h : Excludes E A k) :
    Candidate o vs.length ps.length k s.length := ⟨_,_,_,_,_,_,_,mo,D,h,rfl,rfl,rfl⟩

theorem feasible (h : Candidate o n p k T) : Feasible o n p k T := by
  obtain ⟨_,_,_,_,_,_,_,mo,d,e,w,r,t⟩ := h
  exact ⟨_,_,_,_,_,_,_,mo,d,ordinary e,r,w,t⟩

theorem proposed (o : Bool) (n p k : Nat) (hn : 0<n) (hp : 0<p) :
    ∃ T, Candidate o n p k T ∧ (∀ U, Candidate o n p k U → U≤T) ∧
      Ready o n p k T ∧ Sourced o n p k T := by
  obtain ⟨s,z,v⟩ := Offline.base hn hp
  obtain ⟨P,V,E,C,t,L,R,D,order,full,g,j,i,c⟩ := Offline.fromDAG z
  have card := Origin.labels D full
  rw [i,c] at card
  let A := if o then C else All
  have mode : Mode o A := by cases o; exact rfl;exact order
  have h : Excludes E A k := by
    intro r m u e _ w
    exact Strong.fromWalk (A:=(· ≠ ·)) (r:=r) (v:=u) (e:=e) (m:=m)
      ⟨w.pos,w.river,w.step,w.diff,w.diff⟩ (fun {_ _} step => g step)
  have low : Candidate o n p k s := ⟨_,_,_,_,_,_,_,mode,D,h,j,i,c⟩
  obtain ⟨T,ok,_,best⟩ := boundedMax (Candidate o n p k) (p*n) ⟨s,low,(feasible low).area⟩
  have top : ∀ U, Candidate o n p k U → U≤T := fun a w => best a w (feasible w).area
  have base := top s low
  have clean : Ready o n p k T := by
    obtain ⟨_,_,_,_,_,_,_,mo,d,f,rfl,rfl,rfl⟩ := ok
    exact cleanTest d mo (by omega) f
  exact ⟨T,ok,top,clean,sourceTest (by omega) (by omega) (by omega) clean⟩

end Bridge.Clean.Wing.Option
