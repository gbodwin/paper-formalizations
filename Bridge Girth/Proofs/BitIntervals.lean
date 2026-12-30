import BitBook
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}
variable {G H D : Arcs} {d e : Nat × Nat} {x y z a b : Nat} {l : Arcs}
variable {b m h : Nat} {X Y : Type}
namespace Oracle

def Interior (E : Edge P V) (q : P) (x : V) := (∃ y, E q y x) ∧ ∃ z, E q x z

noncomputable def cells (s : Rows P V) (E : Edge P V) :=
  select s (fun e => Interior E e.1 e.2)

theorem cellCount (u : Data E s ps vs) : s.length ≤ (cells s E).length + 2*ps.length := by
  let L := select s (fun e => ¬Interior E e.1 e.2)
  let hasLeft := fun e : P × V => ∃ y, E e.1 y e.2
  have nd : L.Nodup := sub.nodup u.nd
  have a : count L hasLeft ≤ ps.length := by
    apply cardMap (f:=Prod.fst) (sub.nodup nd)
    · exact fun _ m => u.row _ (sel.mp (sel.mp m).1).1
    rintro ⟨r,x⟩ i ⟨q,y⟩ j eq
    change r=q at eq
    subst q
    obtain ⟨⟨p,t⟩,l⟩ := And.intro (sel.mp (sel.mp i).1) (sel.mp i).2
    obtain ⟨⟨b,c⟩,w⟩ := And.intro (sel.mp (sel.mp j).1) (sel.mp j).2
    refine Prod.ext rfl (Classical.byContradiction (fun ne => ?_))
    rcases u.sys.total (show inc s r x from p) b ne with h|h
    · exact t ⟨l,_,h⟩
    exact c ⟨w,_,h⟩
  have b : count L (fun e => ¬hasLeft e) ≤ ps.length := by
    apply cardMap (f:=Prod.fst) (sub.nodup nd)
    · exact fun _ m => u.row _ (sel.mp (sel.mp m).1).1
    rintro ⟨r,x⟩ i ⟨q,y⟩ j eq
    change r=q at eq
    subst q
    refine Prod.ext rfl (Classical.byContradiction (fun ne => ?_))
    rcases u.sys.total (show inc s r x from (sel.mp (sel.mp i).1).1)
        (sel.mp (sel.mp j).1).1 ne with h|h
    · exact (sel.mp j).2 ⟨_,h⟩
    exact (sel.mp i).2 ⟨_,h⟩
  have := part L hasLeft
  have h : (cells s E).length + L.length=s.length := part s _
  omega

def retain (E : Edge P V) (t : Rows P V) (q : P) (x : V) :=
  ¬Interior E q x ∨ (q,x)∈t

theorem kept {r : P} {e : V × V} (u : Data E s ps vs) (t : Rows P V)
    (f : Link.Span s E r e) : Link.Span (retained s (retain E t)) (restrict E (retain E t)) r e := by
  obtain ⟨i,j⟩ := u.sys.support f.1
  have l : retain E t r e.1 := by
    left
    rintro ⟨⟨_,b⟩,_⟩
    exact Nat.not_le_of_lt (u.rise b) (f.2 _ (u.sys.support b).1).1
  have h : retain E t r e.2 := by
    left
    rintro ⟨_,_,b⟩
    exact Nat.not_le_of_lt (u.rise b) (f.2 _ (u.sys.support b).2).2
  refine ⟨⟨f.1,l,h⟩,?_⟩
  intro x a
  obtain ⟨m,g⟩ := sel.mp a
  obtain ⟨b,c⟩ := f.2 _ m
  constructor
  · rcases u.compareIx i m b with eq|p'
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_of_lt ((u.filtered _).rise ⟨p',l,g⟩)
  rcases u.compareIx m j c with eq|p'
  · rw [eq];exact Nat.le_refl _
  exact Nat.le_of_lt ((u.filtered _).rise ⟨p',g,h⟩)

theorem connect {G : List (V × V)} {x y : V} {r : P} (u : Data E s ps vs)
    (edges : ∀ ⦃a b⦄, unionNet E a b → (a,b)∈G) (e : E r x y) : Connect G x y := by
  obtain ⟨_,t⟩ := segment u e
  clear e
  induction t with
  | nil => exact stay _ _
  | step a _ ih => exact (direct (edges a)).join ih

def recovers (s : Rows P Nat) (E : Edge P Nat) (read : Decoder) (w : List Bool)
    (cell : P × Nat) :=
  ∃ e l, Link.Span s E cell.1 e ∧ read w e=some l ∧ cell.2∈e.1::l.map Prod.snd

theorem viaRows {E : Edge P Nat} {s : Rows P Nat} (u : Data E s ps (List.range n))
    (a : Absolute E) (g : DAG E) (fit : ps.length≤n*n) (v : Bound n ps.length b) :
    s.length ≤ b+2*ps.length := by
  let D := Link.goals s E (List.range n)
  have j : D.Nodup := sub.nodup (gridND u.vertices u.vertices)
  have i : Within D (List.range n) := fun _ m => squareMem.mp (sel.mp m).1
  obtain ⟨Z,subZ,nd,inZ,len⟩ := Distance.pad j i (Link.goalsLe u) fit
  obtain ⟨read,enc⟩ := v
  suffices (cells s E).length ≤ b from Nat.le_trans (cellCount u) (Nat.add_le_add_right this _)
  apply counting (sub.nodup u.nd) (recovers s E read)
  intro t _
  let F := restrict E (retain E t)
  let G := select (Distance.square (List.range n)) (fun e => unionNet F e.1 e.2)
  obtain ⟨d,safe,dag⟩ := thinning u a g (retain E t)
  have fg : ∀ ⦃x y⦄, unionNet F x y → (x,y)∈G := by
    rintro x y ⟨q,h⟩
    obtain ⟨l,r⟩ := d.sys.support h.1
    exact sel.mpr ⟨squareMem.mpr ⟨d.col _ l,d.col _ r⟩,q,h⟩
  obtain ⟨w,iw,c⟩ := enc G Z (sub.nodup (gridND u.vertices u.vertices)) nd
    (fun _ m => squareMem.mp (sel.mp m).1) inZ len
  have exactAnswer : ∀ {q e}, Link.Span s E q e → ∃ l, read w e=some l ∧
      ∀ z, z∈e.1::l.map Prod.snd ↔ inc (retained s (retain E t)) q z := by
    intro q e h
    have hit : e∈D := sel.mpr ⟨squareMem.mpr ⟨u.col _ (u.sys.support h.1).1,
      u.col _ (u.sys.support h.1).2⟩,q,h⟩
    have k := kept u t h
    obtain ⟨l,eq,p'⟩ := positive (c e (subZ hit)) (connect d fg k.1)
    obtain ⟨m,o⟩ := d.sys.support k.1
    refine ⟨l,eq,fun z => ?_⟩
    rw [visits d safe dag m o p' (fun _ b => (sel.mp b).2)]
    exact ⟨And.left,fun r => ⟨r,k.2 _ r⟩⟩
  refine ⟨w,iw,?_⟩
  rintro ⟨q,z⟩ m
  obtain ⟨i,e⟩ := sel.mp m
  constructor
  · intro k
    obtain ⟨_,p'⟩ := e.1
    obtain ⟨e,_,h⟩ := Link.getSpan u p'
    obtain ⟨l,eq,visit⟩ := exactAnswer h
    exact ⟨e,l,h,eq,(visit z).mpr (sel.mpr ⟨i,.inr k⟩)⟩
  rintro ⟨a,l,h,eq,t'⟩
  obtain ⟨l',eq',visit⟩ := exactAnswer h
  have same := Option.some.inj (eq.symm.trans eq')
  subst l'
  exact (sel.mp ((visit z).mp t')).2.resolve_left (fun no => no e)


theorem lower (hn : 2≤n) (hp : 0<p) (fit : p≤n*n)
    (v : Bound n p b) (rp : Value n p k) : k≤114*b := by
  have pp := small hn fit v
  have pos : 0<n := by omega
  obtain ⟨_,u⟩ := existsOpt pos hp
  obtain ⟨_,_,_,kk⟩ := theorem37 hn hp fit rp u
  obtain ⟨_,⟨P,V,E,A,s,ps,vs,d,_,_,g,h,rfl,rfl,rfl⟩,_,e⟩ := corollary42 pos hp u.1
  have abs := Strong.Compare.dagAbsolute d h g
  obtain ⟨N⟩ := Link.naming pos
  have dag : DAG (rename N E) := by
    obtain ⟨f,up⟩ := g
    refine ⟨f ∘ N.read,?_⟩
    rintro q x y ⟨a,b,t,rfl,rfl⟩
    simp only [Function.comp_apply,N.undo _ (d.col _ (d.sys.support t).1),
      N.undo _ (d.col _ (d.sys.support t).2)]
    exact up t
  have := viaRows (image d N) (transport d N abs) dag fit v
  rw [List.length_map] at this
  omega
end Oracle
end Bridge.Clean.Offline
