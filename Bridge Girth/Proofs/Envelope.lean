import PairBudget
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {A : P → P → Prop} {s : Rows P V} {ps : List P} {vs : List V}
  {E : Edge P V} {o : Bool} {k n p T : Nat}

theorem owner (d : Data E s ps vs) (mode : Mode o A) (free : Free E A k) (hk : 2 ≤ k)
    {a b : P} {x y : V} (e : E a x y) (e' : E b x y) : a = b := by
  have distinct : x ≠ y := by intro eq; subst y; exact d.sys.irr e
  have impossible : ∀ a b, E a x y → E b x y → A a b → a ≠ b → False := by
    intro r t ar bt rt ne
    let v := fun i : Nat => if i = 0 then x else y
    refine free (m := 1) (r := t) (e := fun _ => r) (v := v) hk
      ⟨⟨by omega,bt,?_,fun _ _ => rt,fun _ _ => ne⟩,?_,?_⟩
    · intro i hi; rw [show i = 0 by omega]; exact ar
    · intro i j lt le; rw [show i = 0 by omega,show j = 1 by omega]; exact distinct
    · intro i j lt le; omega
  by_cases eq : a = b
  · exact eq
  exfalso
  cases o with
  | false =>
    change A = All at mode
    subst A
    exact impossible a b e e' trivial eq
  | true =>
    change Strict A at mode
    exact (mode.total a b eq).elim (fun z => impossible a b e e' z eq)
      (fun z => impossible b a e' e z (Ne.symm eq))

theorem rowCap (d : Data E s ps vs) (mode : Mode o A) (free : Free E A k) (hk : 2 ≤ k) :
    (collisions s Prod.fst).length ≤ 2*(vs.length*vs.length) := by
  classical
  let g := fun z : (P × V) × (P × V) =>
    ((z.1.2,z.2.2), decide (E z.1.1 z.1.2 z.2.2))
  let t := (square vs).map (fun x => (x,true)) ++ (square vs).map (fun x => (x,false))
  have size : t.length = 2*(vs.length*vs.length) := by simp [t,sqLength,Nat.two_mul]
  rw [← size]
  apply cardMap (f := g) (sub.nodup (sqND d.nd))
  · intro z hz
    obtain ⟨mem,_⟩ := sel.mp hz
    obtain ⟨a,b⟩ := inSquare.mp mem
    have xy := inSquare.mpr (And.intro (d.col _ a) (d.col _ b))
    unfold t g
    apply List.mem_append.mpr
    cases decide (E z.1.1 z.1.2 z.2.2) with
    | false => exact .inr (List.mem_map.mpr ⟨_,xy,rfl⟩)
    | true => exact .inl (List.mem_map.mpr ⟨_,xy,rfl⟩)
  · rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ hz ⟨⟨r,u⟩,⟨t',w⟩⟩ hq eq
    obtain ⟨m,ab,ne⟩ := sel.mp hz
    obtain ⟨m',rt,_⟩ := sel.mp hq
    obtain ⟨pa,pb⟩ := inSquare.mp m
    obtain ⟨pr,pt⟩ := inSquare.mp m'
    change a = b at ab
    change r = t' at rt
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    change x = u at e₁
    change y = w at e₂
    subst b; subst t'; subst u; subst w
    have diff : x ≠ y := by intro h; subst y; exact ne rfl
    have iff : E a x y ↔ E r x y := by simpa using f
    have same : a = r := by
      by_cases h : E a x y
      · exact owner d mode free hk h (iff.mp h)
      exact owner d mode free hk ((d.sys.total pa pb diff).resolve_left h)
        ((d.sys.total pr pt diff).resolve_left (fun t => h (iff.mpr t)))
    subst r; rfl

theorem colCap (d : Data E s ps vs) (lin : Linear E) (free : Free E All k) (hk : 2 ≤ k) :
    (collisions s Prod.snd).length ≤ ps.length*ps.length := by
  rw [← sqLength ps]
  apply cardMap (f := fun z => (z.1.1,z.2.1)) (sub.nodup (sqND d.nd))
  · intro z hz
    obtain ⟨a,b⟩ := inSquare.mp (sel.mp hz).1
    exact inSquare.mpr ⟨d.row _ a,d.row _ b⟩
  · rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ hz ⟨⟨r,u⟩,⟨t,w⟩⟩ hq eq
    obtain ⟨m,xy,ne⟩ := sel.mp hz
    obtain ⟨m',uw,_⟩ := sel.mp hq
    obtain ⟨pa,pb⟩ := inSquare.mp m
    obtain ⟨pr,pt⟩ := inSquare.mp m'
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    change x = y at xy; change u = w at uw
    change a = r at e; change b = t at f
    subst y; subst w; subst r; subst t
    by_cases same : x = u
    · subst u; rfl
    have diff : a ≠ b := by intro h; subst b; exact ne rfl
    exfalso
    rcases d.sys.total pa pr same with a'|a' <;> rcases d.sys.total pb pt same with b'|b'
    · exact diff (owner d (o := false) rfl free hk a' b')
    · exact lin a' b'
    · exact lin b' a'
    · exact diff (owner d (o := false) rfl free hk a' b')

theorem Feasible.row (h : Feasible o n p k T) (hk : 2 ≤ k) :
    T ≤ p + 2*(n*n) ∧ (T ≤ 4*p ∨ T*T ≤ 16*p*(n*n)) := by
  obtain ⟨_,_,_,_,_,_,_,mode,d,free,rfl,rfl,rfl⟩ := h
  obtain ⟨l,r⟩ := collisionBudget d.nd d.row _ (rowCap d mode free hk)
  exact ⟨l,r.imp_right (fun z => by
    rw [show 16 = 8*2 by rfl,Nat.mul_right_comm 8 2,Nat.mul_assoc (8 * _ ) 2]; exact z)⟩

theorem Feasible.col (h : Feasible false n p k T) (hk : 3 ≤ k) :
    T ≤ 2*(n+p*p) ∧ (T ≤ 8*n ∨ T*T ≤ 32*n*(p*p)) := by
  obtain ⟨_,_,E,A,_,l,_,mode,d,free,rfl,rfl,rfl⟩ := h
  change A = All at mode
  subst A
  obtain ⟨rank,inj⟩ := ranking l
  have half := halfSize d.nd (d.sys.halfKeep free hk rank)
  have slim := d.filtered (keep E rank)
  obtain ⟨a,b⟩ := collisionBudget slim.nd slim.col _ (colCap slim (d.linear rank inj)
    (free.restrictTo _) (by omega))
  refine ⟨by omega,b.imp (fun z => by omega) ?_⟩
  intro z
  have upper := Nat.mul_le_mul half half
  rw [Nat.mul_mul_mul_comm] at upper
  apply Nat.le_trans upper
  have z' := Nat.mul_le_mul_left (2*2) z
  simp only [← Nat.mul_assoc] at z' ⊢
  exact z'
end Bridge.Clean
