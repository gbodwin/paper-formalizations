import OriginWindow
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

noncomputable def bands (E : Edge P V) (s : Rows P V) (p : Nat) :=
  tag s Prod.fst (along E) (width s.length p)

/-- The first budgeted selection of whole blocks may take place before
cutting short returns. The other budget and regularities are then automatic. -/
theorem finish (d : Data E s ps vs) (pos : 0<s.length) (free : Free E A k)
    {o : Bool} (mode : Mode o A) {l : List (P × Nat)}
    (ll : l.Nodup) (lp : l.length≤ps.length) (ts : t.Sublist s)
    (fit : ∀ z∈t, bands E s ps.length z ∈ l)
    (massive : s.length ≤ 4*t.length) (guard : Guard E (bands E s ps.length) t k) :
    CleanWitness o vs.length ps.length k s.length := by
  obtain ⟨rank,inj⟩ := ranking ps
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (List.length_pos_iff.mp pos)
  have pz := List.length_pos_of_mem (d.col x hx)
  let f := bands E s ps.length
  let g := tag s Prod.snd (across rank) (width s.length vs.length)
  have h : Lifted f g := ⟨fun _ => rfl,fun _ => rfl⟩
  have side := colSide rank inj d.row
  obtain ⟨rr,v,dr,br,vt,hv,gv⟩ := side.sample d.vertices d.col
    (Nat.zero_lt_succ _) (room pz) ts
  obtain ⟨u,L,R,uv,ls,rs,cost,fu,gu,fl,gl⟩ :=
    peel f g (floorMass s.length ps.length) (floorMass s.length vs.length) v l rr
      (fun z i => fit z (vt.subset i)) gv
  have us := uv.trans (vt.trans ts)
  have frac : s.length ≤ 16*u.length := by
    have := payment lp s.length
    have := payment br s.length
    omega
  have left : Eligible u f L ps.length s.length :=
    ⟨ls.nodup ll,Nat.le_trans ls.length_le lp,fu,fun y hy =>
      ⟨fl y hy,Nat.le_trans (mono us) ((rowSide d.sys).cap d.nd (Nat.zero_lt_succ _) y)⟩⟩
  have right : Eligible u g R vs.length s.length :=
    ⟨rs.nodup dr,Nat.le_trans rs.length_le br,gu,fun y hy =>
      ⟨gl y hy,Nat.le_trans (mono us) (side.cap d.nd (Nat.zero_lt_succ _) y)⟩⟩
  let z := u.map (pair f g)
  have len : z.length=u.length := List.length_map _
  have a : Eligible z Prod.fst L ps.length s.length := Eligible.map left
  have b : Eligible z Prod.snd R vs.length s.length := Eligible.map right
  have big : s.length≤16*z.length := by omega
  let B : P × Nat → P × Nat → Prop := if o then ordered A else All
  have mo : Mode o B := by
    cases o
    · rfl
    exact Strict.lift mode
  have ok : Respect A B := by
    cases o
    · change A=All at mode;subst A;unfold Respect;intros;trivial
    exact respects _
  exact ⟨_,_,_,B,z,L,R,mo,⟨h.system d.sys us,mapDistinct (us.nodup d.nd)
    (fun i _ j _ => h.inject i j),a.nd,b.nd,a.cover,b.cover⟩,
    project d.sys.orders free h (guard.thin (uv.trans vt)) (liftRef d.sys us _ h.col ok),
    Nat.le_trans (Nat.le_of_eq len) us.length_le,big,a.regular pos big,b.regular pos big⟩

theorem repair (d : Data E s ps vs) (pos : 0<s.length) (free : Free E A k)
    {o : Bool} (mode : Mode o A) (cheap :
      ∀ l u, List.Nodup l → List.length l≤ps.length → List.Sublist u s →
      s.length≤2*List.length u → (∀ z∈u,bands E s ps.length z∈l) →
      ∃ t,List.Sublist t u ∧ s.length ≤ 4*List.length t ∧ Guard E (bands E s ps.length) t k) :
    CleanWitness o vs.length ps.length k s.length := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (List.length_pos_iff.mp pos)
  have py := List.length_pos_of_mem (d.row x hx)
  obtain ⟨l,u,ll,lp,us,sz,fit⟩ := (rowSide d.sys).sample d.labels d.row
    (Nat.zero_lt_succ _) (room (T:=s.length) py) (List.Sublist.refl _)
  obtain ⟨t,tu,m,g⟩ := cheap l u ll lp us sz fit
  exact finish d pos free mode ll lp (tu.trans us) (fun z i => fit z (tu.subset i)) m g

end Bridge.Clean.Origin
