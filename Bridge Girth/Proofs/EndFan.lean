import EndLayers
set_option autoImplicit false
namespace Bridge.Clean.Hop.Interior
open Dye Core
variable {P V : Type} {s t a b : Rows P V} {E F : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d : Nat}
  {f : V → Nat} {r q : P} {x y z : V}


variable {Y : List V} {I : List P}

def Unique (E : Edge P V) := ∀ ⦃r q x y⦄, E r x y → E q x y → r=q

def stopped (E : Edge P V) (x : V) (Y : List V) (h : Nat) (s : Rows P V) (z : P × V) :=
  z.2=x ∧ h ≤ depth E s z ∧ ∀ y, E z.1 y x → y ∈ Y

theorem fan (nd : s.Nodup) (own : Unique E) (x : V) (Y : List V) (h : Nat) :
    count s (stopped E x Y h s)*h ≤ Y.length := by
  let t := select s (stopped E x Y h s)
  let b := select s (fun w => (w.1,x) ∈ t ∧ E w.1 w.2 x)
  have high : b.length ≤ Y.length := by
    apply cardMap (f:=Prod.snd) (sub.nodup nd) Y
    · intro w m
      obtain ⟨_,u,e⟩ := sel.mp m
      exact (sel.mp u).2.2.2 _ e
    intro u mu v mv eq
    have a := (sel.mp mu).2.2
    have c := (sel.mp mv).2.2
    rw [eq] at a
    exact Prod.ext (own a c) eq
  apply Nat.le_trans _ high
  apply minimum b (fun z => (z.1,x)) t h (sub.nodup nd)
  rintro ⟨r,y⟩ m
  obtain ⟨_,e,g,_⟩ := sel.mp m
  change y=x at e; subst y
  apply Nat.le_trans g
  apply (sub.nodup nd).length_le_of_subset
  rintro ⟨q,z⟩ a
  obtain ⟨mz,p,k⟩ := sel.mp a
  change q=r at p; subst q
  exact sel.mpr ⟨sel.mpr ⟨mz,m,k⟩,rfl⟩

theorem unionCount {X : Type} (l : List X) (a b : X → Prop) :
    count l (fun z => a z ∨ b z) ≤ count l a + count l b := by
  have h := part (select l (fun z => a z ∨ b z)) a
  have p : count (select l (fun z => a z ∨ b z)) a ≤ count l a := mono sub
  have q : count (select l (fun z => a z ∨ b z)) (fun z => ¬a z) ≤ count l b :=
    Nat.le_trans (weaker (Q:=b) (fun _ m e => (sel.mp m).2.resolve_left e)) (mono sub)
  exact Nat.le_trans (Nat.le_of_eq h.symm) (Nat.add_le_add p q)

theorem deleted (nd : s.Nodup) (x : V) (I : List P) :
    count s (fun z => z.2=x ∧ z.1 ∈ I) ≤ I.length := by
  apply cardMap (f:=Prod.fst) (sub.nodup nd) I
  · intro _ m; exact (sel.mp m).2.2
  intro _ m _ n e
  exact Prod.ext e ((sel.mp m).2.1.trans (sel.mp n).2.1.symm)

end Bridge.Clean.Hop.Interior
