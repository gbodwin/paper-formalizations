import Independent
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X P V : Type} {s : Rows P V} {E : Edge P V} {t : List X}
  {f g h : X → P} {w : X → V} {ps : List P} {p m : Nat}

structure Induced (ps : List P) (t : List X) (f g h : X → P)
    : Prop extends Triangles ps t f g h where
  exactTri : ∀ a b c, shadow t f g h c a b → ∃ i ∈ t, f i=a ∧ g i=b ∧ h i=c

theorem Triangles.swap (tr : Triangles ps t f g h) : Triangles ps t g f h :=
  ⟨tr.labels,tr.nd,fun _ m => ⟨(tr.mem _ m).2.1,(tr.mem _ m).1,(tr.mem _ m).2.2⟩,
   fun i a j b e q => tr.ab i a j b q e,tr.bc,tr.ac⟩

theorem extract (D : Board s t w f g h) (d : Plane E s) (tr : Triangles ps t f g h) :
    ∃ u : List X, u ⊆ t ∧ Induced ps u f g h ∧ t.length ≤ 9*u.length := by
  have a : sparse t (arcs E t w f g h) := fun _ => arcBound D d tr
  have b : sparse t (arcs E t w g f h) := fun _ => arcBound D.flip d tr.swap
  obtain ⟨u,ut,nd,le,ok⟩ := independent a b tr.nd (fun _ m => m)
  refine ⟨u,ut,⟨⟨tr.labels,nd,fun _ m => tr.mem _ (ut m),
    fun _ m _ n => tr.ab _ (ut m) _ (ut n),fun _ m _ n => tr.ac _ (ut m) _ (ut n),
    fun _ m _ n => tr.bc _ (ut m) _ (ut n)⟩,?_⟩,le⟩
  rintro _ _ _ ⟨⟨i,mi,rfl,rfl⟩,⟨j,mj,rfl,eq⟩,⟨q,mq,l,r⟩⟩
  by_cases e : i=j
  · subst j; exact ⟨i,mi,rfl,rfl,rfl⟩
  have z : shadow t f g h (h i) (f i) (g j) :=
    ⟨⟨i,ut mi,rfl,rfl⟩,⟨j,ut mj,rfl,eq⟩,⟨q,ut mq,l,r⟩⟩
  exfalso
  rcases classify D d z with ⟨o,mo,fo,go,ho⟩|x|x
  · exact e ((tr.ac _ (ut mi) _ mo fo.symm ho.symm).trans
      (tr.bc _ mo _ (ut mj) go (ho.trans eq.symm)))
  · exact ok _ mi _ mj e (.inl ⟨eq.symm,x⟩)
  exact ok _ mi _ mj e (.inr (.inr (.inr ⟨eq,eq.symm ▸ x⟩)))

def attainable (p m : Nat) := ∃ (P X : Type) (ps : List P) (t : List X) (f g h : X → P),
  ps.length=p ∧ t.length=m ∧ Induced ps t f g h

theorem attainable.cap (a : attainable p m) : m ≤ p*p := by
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl,d⟩ := a
  exact d.toTriangles.cap

theorem rsMax (p : Nat) : ∃ m, attainable p m ∧ ∀ z, attainable p z → z ≤ m := by
  have zero : attainable p 0 := by
    refine ⟨Nat,Nat,List.range p,[],id,id,id,List.length_range,rfl,?_,?_⟩
    · exact ⟨List.nodup_range,by simp,by simp,by simp,by simp,by simp⟩
    simp [shadow,side]
  obtain ⟨m,q,_,h⟩ := boundedMax (attainable p) (p*p) ⟨0,zero,zero.cap⟩
  exact ⟨m,q,fun z e => h z e e.cap⟩

noncomputable def rs (p : Nat) := Classical.choose (rsMax p)

theorem rs_spec (p : Nat) : attainable p (rs p) ∧ ∀ z, attainable p z → z ≤ rs p :=
  Classical.choose_spec (rsMax p)

theorem Induced.bound (u : Induced ps t f g h) : t.length ≤ rs ps.length :=
  (rs_spec _).2 _ ⟨_,_,ps,t,f,g,h,rfl,rfl,u⟩

theorem copiesClean (u : Induced ps t f g h) :
    (graph t f g h).copies ps ≤ ps.length*ps.length := by
  have small : ∀ c, (link t f g h ps c).length ≤ ps.length := by
    intro c
    apply cardMap (f := Prod.fst) (sub.nodup (sqND u.labels))
    · intro z m; exact (inSquare.mp (sel.mp m).1).1
    rintro ⟨a,b⟩ m ⟨r,j⟩ n e
    obtain ⟨i,x,f₁,g₁,h₁⟩ := u.exactTri _ _ _ (sel.mp m).2
    obtain ⟨v,y,f₂,g₂,h₂⟩ := u.exactTri _ _ _ (sel.mp n).2
    have := u.ac _ x _ y (f₁.trans (e.trans f₂.symm)) (h₁.trans h₂.symm)
    subst v
    exact Prod.ext e (g₁.symm.trans g₂)
  have a := Dye.mon (s := ps) (f := fun c => (link t f g h ps c).length)
    (g := fun _ => ps.length) (fun c _ => small c)
  rw [Dye.const] at a
  exact a
end Bridge.Clean.Fan
