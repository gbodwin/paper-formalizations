import Itinerary
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}

variable {l : List P}
theorem Run.append (f : Run E l x y) (e : E a y z) : Run E (l++[a]) x z := by
  induction f with
  | nil => exact .step e .nil
  | step g _ ih => exact .step g (ih e)

def Gate (s : Rows P V) (E : Edge P V) (q a : P) (Y : V) (l : List P) :=
  ∃ u v, Run E l Y u ∧ Run E l.reverse v Y ∧
    ∀ x, joint s q a x → E a u x ∧ E a x v

theorem enter (L : Law E A s k) (hk : 3 ≤ k) (g : good F x q a t) :
    Gate s E q a x [t] := by
  obtain ⟨qa,at',m,n,_,l,r,B,_⟩ := g
  have c : joint s a t x := ⟨m.2,n.2⟩
  exact ⟨l,r,.step (back L at' B.1 c B.2.2.1) .nil,
    .step (back L at' c B.2.1 B.2.2.2) .nil,
    fun _ j => otherPivot L hk qa at' m j c B⟩

theorem transfer (L : Law E A s k) (hk : 3 ≤ k)
    (g : good F x q a t) (G : Gate s E q t Y l) :
    Gate s E q a Y (l++[t]) := by
  obtain ⟨u,v,go,ret,bounds⟩ := G
  obtain ⟨ux,xv⟩ := bounds x g.2.2.2.1
  obtain ⟨qa,at',m,n,_,i,j,B,_⟩ := g
  have c : joint s a t x := ⟨m.2,n.2⟩
  refine ⟨i,j,go.append (L.sys.trans ux (back L at' B.1 c B.2.2.1)),?_,
    fun _ w => otherPivot L hk qa at' m w c B⟩
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
  exact .step (L.sys.trans (back L at' c B.2.1 B.2.2.2) xv) ret

def Pen (s : Rows P V) (E : Edge P V) (q t : P) (u v : V) :=
  ∀ z, joint s q t z → E q u z ∧ E q z v

theorem pen (L : Law E A s k) (hk : 3 ≤ k) (g : good F x q a t)
    (B : bracket s E q t x u v) : Pen s E q a u v :=
  fun _ m => enclose L hk g.1 g.2.1 g.2.2.1 g.2.2.2.1 B m

theorem revND : l.reverse.Nodup ↔ l.Nodup := (List.reverse_perm l).nodup_iff

def Access (s : Rows P V) (E : Edge P V) (q a : P) (Y : V) (l : List P) :=
  ∃ u v w, Run E l Y u ∧ Run E l.reverse v Y ∧ joint s q a w ∧ E a u w ∧ E a w v

theorem advance (L : Law E A s k) (g : good F x q a t) (G : Gate s E q a Y l) :
    Access s E q t Y (l++[a]) := by
  obtain ⟨d,e,go,ret,bounds⟩ := G
  obtain ⟨qa,at',m,n,_,i,j,C,_⟩ := g
  obtain ⟨dx,xe⟩ := bounds x m
  have c : joint s a t x := ⟨m.2,n.2⟩
  refine ⟨j,i,x,go.append (L.sys.trans dx C.2.2.2),?_,n,back L at' c C.2.1 C.2.2.2,
    back L at' C.1 c C.2.2.1⟩
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
  exact .step (L.sys.trans C.2.2.1 xe) ret

theorem propagate (L : Law E A s k) (hk : 3 ≤ k)
    (g : good F x q a t) (G : Access s E q a Y l)
    (qr : A q r) (M : joint s q r Y) (B : bracket s E q r Y u v)
    (prior : ∀ p ∈ q::t::a::l, A p r)
    (nd : (q::t::a::l).Nodup) (lim : l.length + 4 ≤ k)
    (start : E q u x ∧ E q x v) : Pen s E q t u v := by
  obtain ⟨d,e,w,go,ret,mw,dw,we⟩ := G
  obtain ⟨qa,at',m,n,_,i,j,C,_⟩ := g
  have qt := L.ord.trans _ _ _ qa at'
  have c : joint s a t x := ⟨m.2,n.2⟩
  obtain ⟨iw,wj⟩ := otherPivot L hk qa at' m mw c C
  have dj := L.sys.trans dw wj
  have ie := L.sys.trans iw we
  have jx := back L at' c C.2.1 C.2.2.2
  have xi := back L at' C.1 c C.2.2.1
  have yu := back L qr B.1 M B.2.2.1
  have vy := back L qr M B.2.1 B.2.2.2
  have tail := (List.nodup_cons.mp nd).2
  have pri : ∀ p ∈ t::a::l, A p r := fun _ m => prior _ (List.mem_cons_of_mem _ m)
  intro z h
  constructor
  · have bad : z=u ∨ E q z u → False := by
      intro fail
      have zx := fail.elim (fun p => (p.symm ▸ start.1 : E q z x)) (fun f => L.sys.trans f start.1)
      have jz := L.sys.trans jx (back L qt h n zx)
      have f : Run E (l++[a]++[t]) Y z := (go.append dj).append jz
      rcases fail with eq|w
      · subst z
        exact block L yu f (by rw [← revND]; simp [revND] at tail ⊢; exact tail)
          (by simpa [or_assoc,or_left_comm,or_comm] using pri) (by simp; omega)
      exact block L yu (f.append w) (by rw [← revND]; simp [revND] at nd ⊢; exact nd)
        (by simpa [or_assoc,or_left_comm,or_comm] using prior) (by simp; omega)
    exact (L.sys.total B.1.1 h.1 (fun e => bad (.inl e.symm))).resolve_right (fun e => bad (.inr e))
  have bad : v=z ∨ E q v z → False := by
    intro fail
    have xz := fail.elim (fun p => (p ▸ start.2 : E q x z)) (fun f => L.sys.trans start.2 f)
    have zi := L.sys.trans (back L qt n h xz) xi
    have f : Run E (t::a::l.reverse) z Y := .step zi (.step ie ret)
    rcases fail with eq|w
    · subst z
      exact block L vy f (by simpa [revND] using tail) (by simpa using pri) (by simp; omega)
    exact block L vy (.step w f) (by simpa [revND] using nd) (by simpa using prior) (by simp; omega)
  exact (L.sys.total h.1 B.2.1.1 (fun e => bad (.inl e.symm))).resolve_right (fun e => bad (.inr e))

end Bridge.Clean.Time.Nest.Scale
