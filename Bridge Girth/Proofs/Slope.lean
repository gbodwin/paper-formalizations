import Separate
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

def rise (U : P × V → Int) (r : P) (x y : V) := U (r,y) - U (r,x)

/-- A single potential coordinate wins strictly on each of its own steps. -/
def Wins (E : Edge P V) (ps : List P) (U : P × V → Int) :=
  ∀ ⦃r x y⦄, NextEdge E r x y → 0 < rise U r x y ∧
    ∀ q ∈ ps, q≠r → rise U q x y < rise U r x y

abbrev Test (P V : Type) := P × V × V × Option P

def form (t : Test P V) : Form (P × V) := fun U =>
  let (r,x,y,q) := t
  rise U r x y - q.elim 0 (fun a => rise U a x y)

def active (E : Edge P V) (t : Test P V) :=
  NextEdge E t.1 t.2.1 t.2.2.1 ∧ t.2.2.2 ≠ some t.1

noncomputable def constraints (E : Edge P V) (ps : List P) (vs : List V) :=
  select (ps.flatMap fun r => vs.flatMap fun x => vs.flatMap fun y =>
    (none :: ps.map some).map fun q => (r,x,y,q)) (active E)

def Blocked (E : Edge P V) (ps : List P) (vs : List V) :=
  Balance form (constraints E ps vs)

theorem eligible (D : Data E s ps vs) {o : Option P} :
    (r,x,y,o) ∈ constraints E ps vs ↔ NextEdge E r x y ∧
      o ≠ some r ∧ (o=none ∨ ∃ q ∈ ps, o=some q) := by
  rw [constraints,sel]
  constructor
  · rintro ⟨m,e,no⟩
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp m
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨c,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨q,mem,eq⟩ := List.mem_map.mp h
    have eq' : q=o := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj eq).2).2).2
    subst q
    refine ⟨e,no,?_⟩
    rcases List.mem_cons.mp mem with h|h
    · exact .inl h
    obtain ⟨t,u,k⟩ := List.mem_map.mp h
    exact .inr ⟨_,u,k.symm⟩
  rintro ⟨e,no,ok⟩
  obtain ⟨a,b⟩ := D.sys.support e.1
  refine ⟨List.mem_flatMap.mpr ⟨r,D.row _ a,List.mem_flatMap.mpr
    ⟨x,D.col _ a,List.mem_flatMap.mpr ⟨y,D.col _ b,List.mem_map.mpr ⟨o,?_,rfl⟩⟩⟩⟩,e,no⟩
  rcases ok with h|⟨t,u,k⟩
  · exact List.mem_cons.mpr (.inl h)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,u,k.symm⟩)

theorem linear (t : Test P V) : Hom (form t) := by
  rintro a b u v
  obtain ⟨r,x,y,_|q⟩ := t <;>
    simp [form,rise,Int.mul_sub] <;> omega

theorem comparison (D : Data E s ps vs) : solves form (constraints E ps vs) U ↔ Wins E ps U := by
  constructor
  · intro h r x y e
    have p := h (r,x,y,none) ((eligible D).mpr ⟨e,by simp,.inl rfl⟩)
    refine ⟨by simpa [form] using p,?_⟩
    intro q m ne
    exact Int.sub_pos.mp (h (r,x,y,some q) ((eligible D).mpr
      ⟨e,by simp [ne],.inr ⟨q,m,rfl⟩⟩))
  intro h t m
  obtain ⟨r,x,y,o⟩ := t
  obtain ⟨e,n,w⟩ := (eligible D).mp m
  rcases w with rfl|⟨q,mq,rfl⟩
  · simpa [form] using (h e).1
  exact Int.sub_pos.mpr ((h e).2 _ mq (fun eq => n (congrArg some eq)))

theorem alternative (D : Data E s ps vs) :
    (∃ U, Wins E ps U) ↔ ¬ Blocked E ps vs := by
  unfold Blocked
  rw [← gordan (fun _ _ => linear _)]
  exact exists_congr (fun _ => (comparison D).symm)

end Bridge.Clean.Hop.Cone
