import Groups
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
  {k L g n p a b A f : Nat} {o : Bool} {ord : P → P → Prop}

/-- Quantitative detour test. No condition is imposed on the other cuts. -/
theorem Data.protectedUpper (d : Data E s ps vs) (mode : Mode o ord)
    (free : Free E ord k) (hk : 2 ≤ k) (vn : vs.length ≤ n)
    (cap : Preserver n p a b A) (posL : 0 < L)
    (small : a*L < b*g) (fit : ps.length*L + s.length ≤ f*p*L) :
    protectedCount E s L g ≤ f*A := by
  classical
  let pred := fun z : P × V => ∃ y, Guard E L g z.1 z.2 y
  let t := select s pred
  let next := fun z => if h : pred z then Classical.choose h else z.2
  have hard : ∀ z ∈ t, Guard E L g z.1 z.2 (next z) := by
    intro z hz
    have h : pred z := (sel.mp hz).2
    simp only [next,dite_eq_left h]
    exact Classical.choose_spec h
  obtain ⟨tags,length,all⟩ := d.tags L
  obtain ⟨D,le,usableD,servesD⟩ := d.groups (t := t) (next := next) posL
    (fun x h => (hard x h).1) tags
  have room := Nat.le_trans le (Nat.le_of_mul_le_mul_right (Nat.le_trans length fit) posL)
  have support : ∀ x y, unionNet E x y → x ∈ vs ∧ y ∈ vs ∧ x ≠ y := by
    rintro x y ⟨r,e,_⟩
    obtain ⟨l,r'⟩ := d.sys.support e
    exact ⟨d.col (r,x) l,d.col (r,y) r',fun eq => d.sys.irr (eq ▸ e : E r y y)⟩
  obtain ⟨H,cost,subgraph,routes⟩ := cap.batch vs (unionNet E) d.vertices vn support D
    (fun z h => (usableD z h).1) room
  apply Nat.le_trans _ cost
  change t.length ≤ H.length
  apply cardMap (f := fun z => (z.2,next z)) (sub.nodup d.nd) H
  · intro z hz
    obtain ⟨pair,hp,left,right⟩ := servesD z hz (all z (sel.mp hz).1)
    obtain ⟨l,low,path⟩ := (usableD pair hp).2
    obtain ⟨m,high,w,w0,wm,walk⟩ := routes pair hp l path
    have short : m < g := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
      (Nat.le_trans high (Nat.mul_le_mul_left a low)) small)
    obtain ⟨i,hi,eq⟩ := (hard z hz).2 _ _ left right ⟨l,low,path⟩ m short w w0 wm
      (fun i hi => subgraph _ _ (walk i hi))
    exact eq ▸ (show (w i,w (i+1)) ∈ H from walk i hi)
  · intro u hu v hv eq
    obtain ⟨x,y⟩ := Prod.mk.inj eq
    have e := (hard u hu).1.1
    rw [x,y] at e
    exact Prod.ext (owner d mode free hk e (hard v hv).1.1) x

/-- Applicable to the original total even when the protected system uses
a strict subset of the original labels or incidences. -/
def Supply (o : Bool) (n p k T L g B : Nat) : Prop :=
  ∃ (Q W : Type) (F : Edge Q W) (A : Q → Q → Prop) (t : Rows Q W)
    (l : List Q) (v : List W), Mode o A ∧ Data F t l v ∧ Free F A k ∧
      l.length ≤ p ∧ v.length ≤ n ∧ t.length ≤ T ∧ T ≤ B*protectedCount F t L g

theorem Supply.bound {T B C : Nat} (h : Supply o n p k T L g B)
    (hk : 2 ≤ k) (cap : Preserver n p a b A) (posL : 0 < L)
    (small : a*L < b*g) (room : T ≤ C*(p*L)) :
    T ≤ B*(C+1)*A := by
  obtain ⟨_,_,_,_,t,l,_,mode,d,free,le,vn,hi,lo⟩ := h
  have fit : l.length*L + t.length ≤ (C+1)*p*L := by
    rw [Nat.mul_assoc (C+1),Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right L le) (Nat.le_trans hi room))
      (Nat.le_of_eq (Nat.add_comm _ _))
  rw [Nat.mul_assoc]
  exact Nat.le_trans lo (Nat.mul_le_mul_left B
    (d.protectedUpper mode free hk vn cap posL small fit))

end Bridge.Clean
