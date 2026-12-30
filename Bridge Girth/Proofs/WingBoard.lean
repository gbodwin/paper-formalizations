import WingFold
set_option autoImplicit false
namespace Bridge.Clean.Wing
variable {P V : Type} {s : Rows P V} {ps : List P} {vs : List V}
  {E : Edge P V} {A : P → P → Prop} {d k H : Nat} {o : Bool}

abbrev rowKey (z : (P × Nat) × (V × Nat)) := z.1.1
abbrev colKey (z : (P × Nat) × (V × Nat)) := z.2.1

/-- Every alleged failure admits the strengthened obstruction on a single
split board. The forbidden feature lists refer to the *original* keys. -/
theorem obstruction (D : Data E s ps vs) (mo : Mode o A) (free : Free E A k)
    (pos : 0<s.length) (nt : vs.length≤s.length) (pt : ps.length≤s.length)
    (pd : 0<d) (h : 32≤H)
    (fail : ¬ Clean o vs.length ps.length k s.length (H*(16*d*d))) :

    ∃ (u c : Expanded P V) (L : List (P × Nat)) (R : List (V × Nat))
      (B : P × Nat → P × Nat → Prop),
      Mode o B ∧ Data (induced E u) u L R ∧
      Caps u L R vs.length ps.length s.length ∧
      Refinement E A (induced E u) B Prod.fst Prod.fst ∧
      (∀ x∈u, (rowKey x,colKey x)∈s) ∧
      (∀ x∈u, ∀ y∈u, rowKey x=rowKey y → colKey x=colKey y → x=y) ∧
      (∀ i j, role (induced E u) B k (atFold (induced E u) B k Prod.fst Prod.fst E i j)) ∧
      c.Sublist u ∧ s.length≤16*u.length ∧ s.length<32*c.length ∧
      (∀ x∈c, Rich (critical (legal (induced E u) B k)) rowKey colKey ps vs d c x) ∧
      ∀ v, List.Sublist v u → ∀ hit, role (induced E u) B k hit →
        H * count v (fun x => ¬Rich hit rowKey colKey ps vs d v x)<s.length := by
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  obtain ⟨r,inj⟩ := ranking ps
  obtain ⟨t,L,R,ts,frac,left,right⟩ :=
    both D.nd D.labels D.vertices (List.length_pos_of_mem (D.row x m))
      (List.length_pos_of_mem (D.col x m)) D.row D.col
      (rowSide D.sys) (colSide r inj D.row) (Nat.le_refl _) (by omega)
  let f := tag s Prod.fst (along E) (width s.length ps.length)
  let g := tag s Prod.snd (across r) (width s.length vs.length)
  let u := t.map (pair f g)
  have len : u.length=t.length := List.length_map _
  have a : Lifted f g := ⟨fun _ => rfl,fun _ => rfl⟩
  have l : Eligible u Prod.fst L ps.length s.length := Eligible.map left
  have w : Eligible u Prod.snd R vs.length s.length := Eligible.map right
  have wide : s.length≤16*u.length := by omega
  have sys : Data (induced E u) u L R := ⟨a.system D.sys ts,
    mapDistinct (ts.nodup D.nd) (fun x _ y _ => a.inject x y),l.nd,w.nd,l.cover,w.cover⟩
  let B : P × Nat → P × Nat → Prop := if o then ordered A else All
  have order : Mode o B := by cases o; exact rfl; exact Strict.lift mo
  have ok : Respect A B := by
    cases o
    · change A=All at mo;subst A;unfold Respect;intros;trivial
    exact respects _
  have cap : Caps u L R vs.length ps.length s.length :=
    ⟨l.budget,w.budget,Nat.le_trans (Nat.le_of_eq len) ts.length_le,
      fun y i => (((l.regular pos wide).dense pt).2 y i).2,
      fun y i => (((w.regular pos wide).dense nt).2 y i).2⟩
  have image : ∀ z∈u, (rowKey z,colKey z)∈s :=
    fun _ i => ts.subset (a.decode i).1
  obtain ⟨c,cu,big,deep,rare⟩ := choices sys order pos cap pd
    (fun z i => D.row _ (image z i)) (fun z i => D.col _ (image z i)) wide h fail
  refine ⟨u,c,L,R,B,order,sys,cap,liftRef D.sys ts _ a.col ok,image,?_,foldRole D.sys.orders free (liftRef D.sys ts _ a.col ok),cu,wide,big,deep,rare⟩
  intro z i y j eq e
  have same : (z.1.1,z.2.1)=(y.1.1,y.2.1) := Prod.ext eq e
  obtain ⟨_,x1,x2⟩ := a.decode i
  obtain ⟨_,y1,y2⟩ := a.decode j
  rw [same] at x1 x2
  exact Prod.ext (x1.symm.trans y1) (x2.symm.trans y2)
end Bridge.Clean.Wing
