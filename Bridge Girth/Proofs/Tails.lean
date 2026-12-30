import PotentialHop
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

variable {S : List (V × V)}

def Cover (E : Edge P V) (s : Rows P V) (S : List (V × V)) (H : Nat) :=
  ∀ ⦃r x y⦄, E r x y → ix E s r y ≤ ix E s r x + H ∨
    Skip E s S r (ix E s r x) (ix E s r y)

theorem cover (D : Data E s ps vs) (o : Strict A) (safe : Separated E A)
    (h : EH vs.length p H) : ∃ S : List (V × V), S.length ≤ p ∧ Cover E s S H := by
  obtain ⟨S,budget,g⟩ := h V vs _ D.vertices rfl (valid D o safe)
  refine ⟨S,budget,?_⟩
  intro r x y ed
  obtain ⟨mx,my⟩ := D.sys.support ed
  obtain ⟨c,m,t,price⟩ := segment (A := A) (n := vs.length) D ed
    (k := ix E s r y) (by omega)
  obtain ⟨d,l,le,lh,u⟩ := g t
  have mem : r ∈ ps := D.row _ mx
  obtain ⟨j,lo,est,tight⟩ := chain D (fun _ _ _ => lifted D o safe mem) u _ (start mx)
  have rise := Nat.mul_le_mul_left (rate A ps vs.length r) (readLow D safe my lo)
  rcases tight (by omega) with ⟨eq,_⟩|⟨_,_,eq,b⟩
  · subst x; exact False.elim (D.sys.irr ed)
  subst j
  exact b.imp_left (by omega)

noncomputable def marks (E : Edge P V) (s : Rows P V) (S : List (V × V)) :=
  select s (fun z => Hit E S z.1 z.2)

theorem charge (D : Data E s ps vs) (o : Strict A) (safe : Separated E A) :
    (marks E s S).length ≤ S.length := by
  apply Time.Nest.Scale.Iter.byChoice
    (fun z w => z.2 = w.1 ∧ E z.1 z.2 w.2) (sub.nodup D.nd)
  · intro z hz
    obtain ⟨y,hy,ed⟩ := (sel.mp hz).2
    exact ⟨_,hy,rfl,ed⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨u,v⟩ ⟨ex,e⟩ ⟨ey,f⟩
  change x=u at ex; change y=u at ey; subst x; subst y
  exact Prod.ext (owner o safe e f) rfl

noncomputable def index (E : Edge P V) (s : Rows P V) (S : List (V × V)) (z : P × V) :=
  pos (marks E s S) (along E) z

theorem gap (D : Data E s ps vs) (C : Cover E s S H)
    (e : E r x y) (same : index E s S (r,x) = index E s S (r,y)) :
    ix E s r y ≤ ix E s r x + H := by
  rcases C e with le|⟨u,hit,lo,hi⟩
  · exact le
  exfalso
  obtain ⟨v,_,ed⟩ := hit
  have mu := (D.sys.support ed).1
  have yes : E r u y := (D.compareIx mu (D.sys.support e).2
    (Nat.le_of_lt hi)).resolve_left (by intro h; subst y; omega)
  have lt : index E s S (r,x) < index E s S (r,y) := by
    apply strict (a := (r,u)) _ (sel.mpr ⟨mu,v,by assumption,ed⟩) _ ⟨rfl,yes⟩
    · exact fun _ _ b => (rowSide D.sys).trans b ⟨rfl,e⟩
    · intro h; exact Nat.not_lt.mpr lo (D.rise h.2)
  omega

theorem localCount (D : Data E s ps vs) (C : Cover E s S H) (r : P) :
    mass s Prod.fst r ≤ (H+1)*(mass (marks E s S) Prod.fst r+1) := by
  let l := select s (fun z => z.1=r)
  let f := index E s S
  rw [Nat.mul_comm,← List.length_range (n := mass (marks E s S) Prod.fst r+1)]
  apply capacity l f
  · intro z hz
    exact List.mem_range.mpr (Nat.lt_succ_of_le
      (weaker (fun _ _ h => h.1.trans (sel.mp hz).2)))
  intro b _
  let t := select l (fun z => f z = b)
  change t.length ≤ H+1
  by_cases empty : t=[]
  · simp [empty]
  have unpack : ∀ z ∈ t, inc s r z.2 ∧ z.1=r ∧ f (r,z.2)=b := by
    rintro ⟨a,x⟩ mem
    obtain ⟨h,eq⟩ := sel.mp mem
    obtain ⟨m,e⟩ := sel.mp h
    change a=r at e; subst a
    exact ⟨m,rfl,eq⟩
  let g := fun z : P × V => ix E s r z.2
  obtain ⟨a,ma,_,_,lo⟩ := ends t g empty
  have bound : ∀ z ∈ t, g z ≤ g a+H := by
    intro z mz
    obtain ⟨u,_,iu⟩ := unpack a ma
    obtain ⟨v,_,iv⟩ := unpack z mz
    rcases D.compareIx u v (lo z mz).1 with eq|ed
    · unfold g; rw [eq]; omega
    exact gap D C ed (iu.trans iv.symm)
  rw [← List.length_range (n := H+1)]
  apply cardMap (f := fun z => g z - g a) (sub.nodup (sub.nodup D.nd))
  · intro z m; have := bound z m; exact List.mem_range.mpr (by omega)
  intro u mu v mv eq
  obtain ⟨a1,a2,_⟩ := unpack u mu
  obtain ⟨b1,b2,_⟩ := unpack v mv
  have h := (lo u mu).1
  have j := (lo v mv).1
  have same : ix E s r u.2 = ix E s r v.2 := show g u = g v by omega
  apply Prod.ext (a2.trans b2.symm)
  exact (D.compareIx a1 b1 (Nat.le_of_eq same)).resolve_right
    (fun e => Nat.ne_of_lt (D.rise e) same)

theorem weighted (D : Data E s ps vs) (o : Strict A) (safe : Separated E A)
    (h : EH vs.length p H) : s.length ≤ (H+1)*(p+ps.length) := by
  obtain ⟨S,b,C⟩ := cover D o safe h
  have a := mon (s := ps) (fun r _ => localCount D C r)
  rw [Time.Nest.totalMass D.labels D.row,scale,add,Dye.const,Nat.mul_one,
    Time.Nest.totalMass (l := marks E s S) D.labels (fun z m => D.row z (sel.mp m).1)] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_trans (charge D o safe) b) _))

end Bridge.Clean.Hop
