import SampleTables
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

def seen (s : Rows P V) (E : Edge P V) (h : Nat) (r : P) (u : V) :=
  ∃ x a, inc s r x ∧ a≠r ∧ E a x u ∧ raw s E a u-raw s E a x ≤ h-2

noncomputable def sample (s : Rows P V) (E : Edge P V) (vs : List V) (h : Nat) (r : P) :=
  select vs (seen s E h r)

noncomputable def row (s : Rows P V) (vs : List V) (a : P) := select vs (inc s a)

noncomputable def moment (s : Rows P V) (ps : List P) (vs : List V) :=
  total ps (fun t => (row s vs t).length*(row s vs t).length)

noncomputable def output (s : Rows P V) (E : Edge P V) (ps : List P) (vs : List V) (h : Nat) :=
  table ps (fun r => table ps (fun t => let l := row s (sample s E vs h r) t
                                        table l (fun _ => l)))

noncomputable def events (l : List (Mark P V)) (s : Rows P V) (E : Edge P V) (h : Nat) :=
  table l (fun i => select l (later s E h i))

def project (z : Mark P V × Mark P V) := (z.1.2.2.1,z.2.2.2)

theorem unpack {i j : Mark P V} (D : Data E s ps vs)
    (m : (i,j)∈events (sheet s E ps vs) s E h) :
    ∃ a b r t x y u v, i=(a,b,r,x,y) ∧ j=(a,b,t,u,v) ∧
      Hit s E a b r x y ∧ Hit s E a b t u v ∧ E a x u ∧ E b y v ∧
      (raw s E a x + raw s E b y)/(h-1)=(raw s E a u + raw s E b v)/(h-1) := by
  obtain ⟨a,b,r,x,y⟩ := i
  obtain ⟨c,d,t,u,v⟩ := j
  obtain ⟨p,q⟩ := member.mp m
  obtain ⟨q,eq,i,j⟩ := sel.mp q
  change (a,b,(raw s E a x + raw s E b y)/(h-1)) =
    (c,d,(raw s E c u + raw s E d v)/(h-1)) at eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj e
  exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,(entries D).mp p,(entries D).mp q,i,j,e⟩

theorem charge (D : Board E s ps vs) (ph : 2≤h) :
    (events (sheet s E ps vs) s E h).length ≤
      total ps (fun r => moment s ps (sample s E vs h r)) := by
  let l := sheet s E ps vs
  have eq : (output s E ps vs h).length=total ps (fun r => moment s ps (sample s E vs h r)) := by
    simp only [output,size,Dye.const,moment]
  rw [← eq]
  apply cardMap (f:=project) (tableND (register D.data)
    (fun _ _ => sub.nodup (register D.data)))
  · rintro ⟨i,j⟩ m
    obtain ⟨a,b,r,t,x,y,u,v,rfl,rfl,p,w,f,g,e⟩ := unpack D.data m
    obtain ⟨x',y'⟩ := D.data.sys.support p.forward
    obtain ⟨u',v'⟩ := D.data.sys.support w.forward
    have c := close (Nat.le_of_lt (rising D.data f)) (Nat.le_of_lt (rising D.data g)) ph e
    have i : u∈row s (sample s E vs h r) t :=
      sel.mpr ⟨sel.mpr ⟨D.data.col _ u',x,a,x',p.leftOther.symm,f,c.1⟩,u'⟩
    have j : v∈row s (sample s E vs h r) t :=
      sel.mpr ⟨sel.mpr ⟨D.data.col _ v',y,b,y',p.rightOther.symm,g,c.2⟩,v'⟩
    exact member.mpr ⟨D.data.row _ x',member.mpr ⟨D.data.row _ u',member.mpr ⟨i,j⟩⟩⟩
  rintro ⟨i,j⟩ m ⟨k,o⟩ n eq
  obtain ⟨a,b,r,t,x,y,u,v,rfl,rfl,p,w,f,g,_⟩ := unpack D.data m
  obtain ⟨c,d,q,z,i,j,k,o,rfl,rfl,p',w',f',g',_⟩ := unpack D.data n
  change (r,t,u,v)=(q,z,k,o) at eq
  cases eq
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := injective D p p' w w' f g f' g'
  rfl

theorem aggregate (D : Board E s ps vs) (ph : 2≤h)
    (max : ∀ r∈ps, mass s Prod.fst r ≤ L)
    (fit : 2*L≤K*(h-1)) :
    let R := (sheet s E ps vs).length
    R*R ≤ ps.length*(ps.length*K)*
      (R+2*total ps (fun r => moment s ps (sample s E vs h r))) := by
  let l := sheet s E ps vs
  let keys := table ps (fun _ => table ps (fun _ => List.range K))
  have nd : keys.Nodup := tableND D.data.labels
    (fun _ _ => tableND D.data.labels (fun _ _ => List.nodup_range))
  have bound : ∀ i∈l, label s E h i∈keys := by
    rintro ⟨a,b,r,x,y⟩ m
    have p := (entries D.data).mp m
    have i := D.data.row _ p.left
    have j := D.data.row _ p.right
    have e := Nat.lt_of_lt_of_le (bounded D.data p.left) (max a i)
    have g := Nat.lt_of_lt_of_le (bounded D.data p.right) (max b j)
    exact member.mpr ⟨i,member.mpr ⟨j,List.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (by omega : 0<h-1)).mpr (by dsimp;omega))⟩⟩
  have u := lower l keys (label s E h) (later s E h) nd (register D.data) bound
    (fun _ i _ j => direction D (sel.mp i).2 (sel.mp j).2)
  have b := charge D ph
  rw [events,size] at b
  have eq : keys.length=ps.length*(ps.length*K) := by
    simp only [keys,size,Dye.const,List.length_range]
  rw [eq] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 b) _))
end Bridge.Clean.Sampling
