import FanGeometry
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X P V : Type} {s : Rows P V} {E : Edge P V} {t : List X}
  {f g h : X → P} {w : X → V}

structure Slot (s : Rows P V) (t : List X) (w : X → V) (f : X → P) : Prop where
  mem : ∀ u ∈ t, inc s (f u) (w u)
  inj : ∀ u ∈ t, ∀ v ∈ t, f u = f v → w u = w v → u=v

structure Board (s : Rows P V) (t : List X) (w : X → V) (f g h : X → P) : Prop where
  left : Slot s t w f
  right : Slot s t w g
  top : Slot s t w h
  fg : ∀ u ∈ t, f u ≠ g u
  fh : ∀ u ∈ t, f u ≠ h u
  gh : ∀ u ∈ t, g u ≠ h u

theorem Board.flip (b : Board s t w f g h) : Board s t w g f h :=
  ⟨b.right,b.left,b.top,fun u m => Ne.symm (b.fg u m),b.gh,b.fh⟩

def side (t : List X) (f g : X → P) (a b : P) :=
  ∃ i ∈ t, f i=a ∧ g i=b

def shadow (t : List X) (f g h : X → P) (c a b : P) :=
  side t f h a c ∧ side t g h b c ∧ side t f g a b

def point (t : List X) (w : X → V) (f g : X → P) (a b : P) (u : V) :=
  ∃ i ∈ t, f i=a ∧ g i=b ∧ w i=u

variable {a b c r j : P} {x y z u v : V}

theorem point.flip (q : point t w f g a b u) : point t w g f b a u := by
  obtain ⟨i,m,e,d,p⟩ := q; exact ⟨i,m,d,e,p⟩

theorem point.use (q : point t w f g a b u) (sf : Slot s t w f) : inc s a u := by
  obtain ⟨i,m,rfl,_,rfl⟩ := q; exact sf.mem i m

theorem point.ne (q : point t w f g a b u) (be : ∀ i ∈ t, f i ≠ g i) : a ≠ b := by
  obtain ⟨i,m,rfl,rfl,_⟩ := q; exact be i m

theorem point.other (q : point t w f g a b u) (q' : point t w f g a r v)
    (sf : Slot s t w f) (ne : b ≠ r) : u ≠ v := by
  obtain ⟨i,m,e,rfl,rfl⟩ := q
  obtain ⟨i',m',e',rfl,rfl⟩ := q'
  intro same
  exact ne (congrArg g (sf.inj i m i' m' (e.trans e'.symm) same))

theorem Slot.unique (sf : Slot s t w f) (sg : Slot s t w g)
    (be : ∀ i ∈ t, f i ≠ g i) (d : Plane E s)
    {i j : X} (mi : i ∈ t) (mj : j ∈ t) (a : f i = f j) (b : g i = g j) : i=j := by
  apply sf.inj _ mi _ mj a
  exact d.meet (be i mi) (sf.mem i mi) (sg.mem i mi)
    (a.symm ▸ sf.mem j mj) (b.symm ▸ sg.mem j mj)

def turn (E : Edge P V) (t : List X) (w : X → V) (f g h : X → P) (c a b : P) :=
  ∃ x y u, point t w f h a c x ∧ point t w g h b c y ∧ point t w f g a b u ∧
    E c x y ∧ E a u x ∧ E b y u

theorem toTurn (D : Board s t w f g h) (d : Plane E s)
    (l : point t w f h a c x) (m : point t w g h b c y) (n : point t w f g a b u)
    (e : E c x y) : turn E t w f g h c a b := by
  obtain ⟨i,mi,ai,ci,xi⟩ := l
  obtain ⟨j,mj,bj,cj,yj⟩ := m
  obtain ⟨o,mo,ao,bo,uo⟩ := n
  have xx : x ≠ u := by
    intro eq
    have io := D.left.inj _ mi _ mo (ai.trans ao.symm) (xi.trans (eq.trans uo.symm))
    subst o
    have ij := D.right.unique D.top D.gh d mi mj (bo.trans bj.symm) (ci.trans cj.symm)
    subst j
    exact d.diff e (xi.symm.trans yj)
  have yy : y ≠ u := by
    intro eq
    have jo := D.right.inj _ mj _ mo (bj.trans bo.symm) (yj.trans (eq.trans uo.symm))
    subst o
    have ij := D.left.unique D.top D.fh d mi mj (ai.trans ao.symm) (ci.trans cj.symm)
    subst j
    exact d.diff e (xi.symm.trans yj)
  have l' : point t w f h a c x := ⟨i,mi,ai,ci,xi⟩
  have m' : point t w g h b c y := ⟨j,mj,bj,cj,yj⟩
  have n' : point t w f g a b u := ⟨o,mo,ao,bo,uo⟩
  exact ⟨x,y,u,l',m',n',e,d.cycle (n'.ne D.fg) (l'.ne D.fh) (m'.ne D.gh)
    (l'.use D.left) (m'.use D.right) (n'.use D.left) (n'.flip.use D.right) e xx yy⟩

theorem classify (D : Board s t w f g h) (d : Plane E s)
    (q : shadow t f g h c a b) :
    (∃ i ∈ t, f i=a ∧ g i=b ∧ h i=c) ∨ turn E t w f g h c a b ∨ turn E t w g f h c b a := by
  obtain ⟨⟨i,mi,ai,ci⟩,⟨j,mj,bj,cj⟩,⟨o,mo,ao,bo⟩⟩ := q
  by_cases same : w i = w j
  · have := D.top.inj i mi j mj (ci.trans cj.symm) same
    subst j
    exact .inl ⟨i,mi,ai,bj,ci⟩
  have l : point t w f h a c (w i) := ⟨i,mi,ai,ci,rfl⟩
  have m : point t w g h b c (w j) := ⟨j,mj,bj,cj,rfl⟩
  have n : point t w f g a b (w o) := ⟨o,mo,ao,bo,rfl⟩
  exact .inr ((d.sys.total (l.flip.use D.top) (m.flip.use D.top) same).imp
    (toTurn D d l m n) (toTurn D.flip d m l n.flip))
end Bridge.Clean.Fan
