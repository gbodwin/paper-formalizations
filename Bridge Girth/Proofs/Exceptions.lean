import Scope
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

variable {R S : List (V × V)}

def endsOf (a : Test P V) := (a.2.1,a.2.2.1)

noncomputable def remaining (E : Edge P V) (ps : List P) (vs : List V) (R : List (V × V)) :=
  select (constraints E ps vs) (fun t => endsOf t ∉ R)

def partialNet (E : Edge P V) (U : P × V → Int) (R : List (V × V)) : Graph V :=
  fun x y c => network E U x y c ∧ (x,y) ∉ R

def UniqueOwner (E : Edge P V) :=
  ∀ ⦃r q x y⦄, E r x y → E q x y → r=q

def Off (E : Edge P V) (ps : List P) (U : P × V → Int) (R : List (V × V)) :=
  ∀ ⦃r x y⦄, NextEdge E r x y → (x,y) ∉ R → 0 < rise U r x y ∧
    ∀ q ∈ ps, q≠r → rise U q x y < rise U r x y

theorem avoiding (D : Data E s ps vs)
    (h : ¬ Balance form (remaining E ps vs R)) : ∃ U, Off E ps U R := by
  obtain ⟨u,g⟩ := (gordan (F := form) (l := remaining E ps vs R)
    (fun _ _ => linear _)).mpr h
  refine ⟨u,?_⟩
  intro r x y e ok
  have p := g (r,x,y,none) (sel.mpr ⟨(eligible D).mpr ⟨e,by simp,.inl rfl⟩,ok⟩)
  refine ⟨by simpa [form] using p,?_⟩
  intro q m ne
  exact Int.sub_pos.mp (g (r,x,y,some q) (sel.mpr ⟨(eligible D).mpr
    ⟨e,by simp [ne],.inr ⟨q,m,rfl⟩⟩,ok⟩))

theorem partialValid (D : Data E s ps vs) (o : UniqueOwner E) (w : Off E ps U R) :
    Valid (partialNet E U R) vs := by
  constructor
  · rintro x y c ⟨⟨r,e,eq⟩,ok⟩
    obtain ⟨a,b⟩ := D.sys.support e.1
    have := (w e ok).1
    exact ⟨D.col _ a,D.col _ b,fun h => D.sys.irr (h ▸ e.1),by omega⟩
  rintro x y c d ⟨⟨r,e,eq⟩,_⟩ ⟨⟨q,g,h⟩,_⟩
  have := o e.1 g.1; subst q; omega

theorem partialTrip (D : Data E s ps vs) (w : Off E ps U R)
    (e : E r x y) (bound : ix E s r y ≤ ix E s r x + k) (inside : R ⊆ S) :
    Skip E s S r (ix E s r x) (ix E s r y) ∨
      ∃ c m, Trip (partialNet E U R) x y c m ∧ (c:Int) = rise U r x y := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases sp : ∃ z, E r x z ∧ E r z y
    · obtain ⟨z,h,g⟩ := sp
      have l := D.rise h
      have t := D.rise g
      rcases ih (ix E s r z-ix E s r x) (by omega) h (by omega) with a|⟨c,i,u,a⟩
      · obtain ⟨v,b,lo,hi⟩ := a
        exact .inl ⟨v,b,lo,by omega⟩
      rcases ih (ix E s r y-ix E s r z) (by omega) g (by omega) with b|⟨d,j,v,b⟩
      · obtain ⟨v,b,lo,hi⟩ := b
        exact .inl ⟨v,b,by omega,hi⟩
      exact .inr ⟨_,_,append u v,by unfold rise at a b ⊢; omega⟩
    by_cases bad : (x,y) ∈ R
    · exact .inl ⟨x,⟨y,inside bad,e⟩,Nat.le_refl _,D.rise e⟩
    have next : NextEdge E r x y := ⟨e,sp⟩
    have p := (w next bad).1
    have e' := Int.toNat_of_nonneg (show 0 ≤ rise U r x y by omega)
    exact .inr ⟨_,_,.go ⟨⟨r,next,e'⟩,bad⟩ (.stay y),e'⟩

end Bridge.Clean.Hop.Cone
