import SubsetFT.Offshoot
import SubsetFT.Checks
namespace SubsetFT.Select
open Directed Review Std Scale Path
variable {n : Nat} {s t u v x i j : Fin n} {G T R : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {a b c d : A} {O U D : Fin n → Prop} {k : Hit.V n}

/-- A split of an optimum really recovers the selected list when the
metric is isolated. No arbitrary rerouting can change the listed path. -/
theorem recoverList (un : Unique G w) (sub : Sub T G) (back : Sub R G)
    (pick : Pick (cut G (.vertex x)) w s t k)
    (l : Walk (cut T (.vertex x)) w s u a) (m : Span (cut G (.vertex x)) w O u v b)
    (r : Walk (cut R (.vertex x)) w v t c)
    (h : Best (cut G (.vertex x)) w s t (a+b+c)) :
    ∃ l₁ l₂ l₃, route (cut T (.vertex x)) w u s l₁ a ∧
      route (cut G (.vertex x)) w v u l₂ b ∧ route (cut R (.vertex x)) w t v l₃ c ∧
      k = l₁ ++ l₂ ++ l₃ := by
  obtain ⟨l₁,f⟩ := walk_to_list l
  obtain ⟨l₂,g⟩ := walk_to_list (spanWalk m)
  obtain ⟨l₃,z⟩ := walk_to_list r
  refine ⟨_,_,_,f,g,z,only un (cutSub _ _) pick ⟨_,?_,h⟩⟩
  exact join (join (changeGraph (fun _ _ e => ⟨sub e.1,e.2⟩) f) g)
    (changeGraph (fun _ _ e => ⟨back e.1,e.2⟩) z)

variable {F : Plan n A}
def pre (F : Plan n A) (x u : Fin n) := F.anc u x ∧ u ≠ x
def post (F : Plan n A) (x t v : Fin n) := F.anc x v ∧ F.anc v t ∧ v ≠ x
def off (F : Plan n A) (t i : Fin n) := ¬F.anc i t

theorem beforeVia (h : pre F x u) (q : Walk (F.C x) F.w F.s u a) :
    Via F.G (tree F.G F.p) F.w F.s u (.vertex x) :=
  viaBefore F.pos F.out (fun z => h.2 (antisymm F.pos h.1 z)) q

theorem detourSplit (xt : F.anc x t) (ns : F.s ≠ x) (nt : t ≠ x)
    (reach : Walk (F.C x) F.w F.s t a) :
    Split F.G (tree F.G F.p) (tree F.G F.p) F.w F.s t x (pre F x) (post F x t) (off F t) := by
  obtain ⟨_,h⟩ := shortest (G := F.C x) (fun _ _ e => F.pos e.1) reach
  have ⟨_,_,sx,_,st⟩ := xt
  have start : pre F x F.s := ⟨⟨0,_,⟨.nil,fun _ p => p.ge F.pos⟩,F.out.2 sx,
    by rw [zero_add];exact sx⟩,ns⟩
  have last' : post F x t t := ⟨xt,⟨_,0,st,.nil,by rw [add_zero];exact st⟩,nt⟩
  refine splitPath start last' (fun _ a b => a.2 (antisymm F.pos a.1 b.1))
    ?_ F.out.1 F.out.1 (fun _ _ h q => beforeVia h q)
    (fun _ _ k _ => Plan.after k.1 k.2.1 k.2.2) h
  intro i j e no nb jt
  rcases xt.compare jt with xj|jx
  · exact nb ⟨xj,jt,e.2.2⟩
  exact no ⟨jx,e.2.2⟩

/-- Exact alternatives, measuring the number of internal detour vertices.
A direct jump has zero. A singleton partial detour has one. -/
def Piece (F : Plan n A) (x t : Fin n) (P : A → Prop) :=
  ∃ u v a c, pre F x u ∧ post F x t v ∧
    Walk (cut (tree F.G F.p) (.vertex x)) F.w F.s u a ∧ Best F.G F.w F.s u a ∧
    Walk (cut (tree F.G F.p) (.vertex x)) F.w v t c ∧ Best F.G F.w v t c ∧
    ((F.C x u v ∧ Best (F.C x) F.w F.s t (a+F.w u v+c)) ∨
    ∃ i j d, F.C x u i ∧ off F t i ∧ Walk (F.J t) F.w i j d ∧ off F t j ∧
      F.C x j v ∧ Best (F.C x) F.w F.s t (a+F.w u i+d+(F.w j v+c)) ∧
      Best (F.J t) F.w i j d ∧ P d)

theorem lemma24 (xt : F.anc x t) (ns : F.s ≠ x) (nt : t ≠ x)
    (reach : Walk (F.C x) F.w F.s t a) : Piece F x t (fun _ => True) := by
  obtain ⟨u,v,a,b,c,p,q,l,bu,m,r,bv,h⟩ := detourSplit xt ns nt reach
  refine ⟨u,v,a,c,p,q,l,bu,r,bv,?_⟩
  rcases m with ⟨e,rfl⟩|⟨i,j,d,e,oi,g,oj,f,rfl⟩
  · exact .inl ⟨e,h⟩
  have mid : Walk (F.J t) F.w i j d := g.mono (fun _ _ y => ⟨y.1.1,y.2⟩)
  have opt : Best (F.C x) F.w F.s t (a+F.w u i+d+(F.w j v+c)) := by
    simpa only [assoc] using h
  refine .inr ⟨i,j,d,e,oi,mid,oj,f,opt,?_,trivial⟩
  have left : Walk (F.C x) F.w F.s i (a+F.w u i) :=
    .step (l.mono (fun _ _ y => ⟨F.out.1 y.1,y.2⟩)) e
  have right : Walk (F.C x) F.w j t (F.w j v+c) :=
    (singleArc f).append (r.mono (fun _ _ y => ⟨F.out.1 y.1,y.2⟩))
  exact SubsetFT.lemma24 (fun y => F.anc y t) xt left mid right opt

end SubsetFT.Select
