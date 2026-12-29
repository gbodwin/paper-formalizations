import SubsetFT.Unions
import SubsetFT.Scope
namespace SubsetFT.Select
open Review Directed Std Scale
variable {n : Nat} {s t u v x y z : Fin n} {G T R : Rel n} {f : Fault n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p : Fin n → Fin n}
variable {a b c : A} {U D O : Fin n → Prop}

def inside (G : Rel n) (O : Fin n → Prop) : Rel n := fun i j => G i j ∧ O i ∧ O j

def Span (G : Rel n) (w : Cost n A) (O : Fin n → Prop) (u v : Fin n) (b : A) :=
  (G u v ∧ b = w u v) ∨
  ∃ i j d, G u i ∧ O i ∧ Walk (inside G O) w i j d ∧ O j ∧ G j v ∧ b = w u i + d + w j v

theorem spanWalk (h : Span G w O u v b) : Walk G w u v b := by
  rcases h with ⟨e,rfl⟩|⟨_,_,_,e,_,q,_,g,rfl⟩
  · exact singleArc e
  exact .step ((singleArc e).append (q.mono (fun _ _ h => h.1))) g

def Cross (G : Rel n) (w : Cost n A) (U D O : Fin n → Prop) (s t : Fin n) (d : A) :=
  ∃ u v a b c, U u ∧ D v ∧ Walk G w s u a ∧ Span G w O u v b ∧ Walk G w v t c ∧ d = a+b+c

theorem crossPath (us : U s) (dt : D t) (dis : ∀ i, U i → ¬ D i)
    (part : ∀ i j, G i j → ¬U j → ¬D j → O j) (p : Walk G w s t a) :
    Cross G w U D O s t a := by
  suffices ∀ {y a}, Walk G w s y a → Cross G w U D O s y a ∨
      (¬D y ∧ (U y ∨ ∃ u i b c, U u ∧ Walk G w s u b ∧ G u i ∧ O i ∧
        Walk (inside G O) w i y c ∧ O y ∧ a = b + (w u i + c))) from
    (this p).resolve_right (fun h => h.1 dt)
  intro y a q
  induction q with
  | nil => exact .inr ⟨dis _ us,.inl us⟩
  | @step x y d q e ih =>
    rcases ih with ⟨u,v,a,b,c,i,j,l,m,r,rfl⟩|⟨_,h⟩
    · exact .inl ⟨u,v,a,b,_,i,j,l,m,.step r e,assoc _ _ _⟩
    by_cases dy : D y
    · left
      rcases h with h|⟨u,i,b,c,k,l,g,o,m,ox,rfl⟩
      · exact ⟨x,y,_,_,0,h,dy,q,.inl ⟨e,rfl⟩,.nil,(add_zero _).symm⟩
      exact ⟨u,y,_,_,0,k,dy,l,.inr ⟨i,x,c,g,o,m,ox,e,rfl⟩,.nil,by rw [add_zero,assoc b]⟩
    refine .inr ⟨dy,?_⟩
    by_cases uy : U y
    · exact .inl uy
    have oy := part _ _ e uy dy
    right
    rcases h with h|⟨u,i,b,c,k,l,g,o,m,ox,rfl⟩
    · exact ⟨x,y,d,0,h,q,e,oy,.nil,oy,by rw [add_zero]⟩
    exact ⟨u,i,b,_,k,l,g,o,.step m ⟨e,ox,oy⟩,oy,by rw [assoc,assoc]⟩

/-- Exact split, with the first and last portions in the two reference trees. -/
def Split (G T R : Rel n) (w : Cost n A) (s t x : Fin n) (U D O : Fin n → Prop) :=
  let f := Fault.vertex x
  ∃ u v a b c, U u ∧ D v ∧ Walk (cut T f) w s u a ∧ Best G w s u a ∧
    Span (cut G f) w O u v b ∧ Walk (cut R f) w v t c ∧ Best G w v t c ∧
    Best (cut G f) w s t (a+b+c)

theorem splitPath (us : U s) (dt : D t) (dis : ∀ i, U i → ¬D i)
    (part : ∀ i j, cut G (.vertex x) i j → ¬U j → ¬D j → O j)
    (sub : Sub T G) (back : Sub R G)
    (pre : ∀ i d, U i → Walk (cut G (.vertex x)) w s i d → Via G T w s i (.vertex x))
    (post : ∀ i d, D i → Walk (cut G (.vertex x)) w i t d → Via G R w i t (.vertex x))
    (h : Best (cut G (.vertex x)) w s t a) : Split G T R w s t x U D O := by
  obtain ⟨u,v,b,c,d,k,l,p,m,q,rfl⟩ := crossPath us dt dis part h.1
  obtain ⟨e,be,r⟩ := pre _ _ k p
  obtain ⟨g,bg,z⟩ := post _ _ l q
  have le := be.2 (p.mono (cutSub _ _))
  have ld := bg.2 (q.mono (cutSub _ _))
  refine ⟨u,v,e,c,g,k,l,r,be,m,z,bg,?_,?_⟩
  · exact ((r.mono (fun _ _ i => ⟨sub i.1,i.2⟩)).append (spanWalk m)).append
      (z.mono (fun _ _ i => ⟨back i.1,i.2⟩))
  exact fun _ y => le_trans ((shift _ _ _).mpr ((shift _ _ _).mpr le))
    (le_trans (leftShift.mpr ld) (h.2 y))

theorem viaBefore (pos : Positive G w) (out : Out G (tree G p) w s)
    (h : ¬Below G w s p x u) (q : Walk (cut G (.vertex x)) w s u a) :
    Via G (tree G p) w s u (.vertex x) :=
  Classical.byContradiction (fun bad => h (belongs (dV := true) pos out ⟨⟨_,q⟩,bad⟩))

theorem antisymm (pos : Positive G w) (h : Below G w s p x y) (k : Below G w s p y x) : x = y := by
  obtain ⟨a,b,r,q,m⟩ := h
  obtain ⟨c,d,z,l,g⟩ := k
  rw [z.unique m] at g
  have le := g.unique r
  have low := grow (a := a+b) ((l.mono (G := G) (fun _ _ e => e.1)).ge pos)
  rw [le] at low
  exact walkZero pos (q.mono (fun _ _ e => e.1)) (leftShift.mp (by rwa [add_zero]))

theorem atRoot (pos : Positive G w) (ne : s ≠ x) : ¬Below G w s p x s := by
  rintro ⟨_,_,h,q,m⟩
  exact ne (walkZero pos h.1 (le_trans (grow ((q.mono (G := G) (fun _ _ e => e.1)).ge pos)) (m.2 .nil)))

end SubsetFT.Select
