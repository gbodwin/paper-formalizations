import IndCut
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {L : List (Piece V)} {t r : Piece V}
variable {C : Costs V}
variable {B : ∀ d, Row C G o d} {F : V × V → Piece V}

def Live (B : ∀ d, Row C G o d) (t : Piece V) := ∃ d, t∈(B d).parts

theorem Live.key (i : Live B t) : t.key∈G ∧ t∈(B (o t.key)).parts := by
  obtain ⟨d,k⟩ := i
  have ⟨g,h⟩ := ((B d).keys _).mp ⟨t,k,rfl⟩
  rw [h];exact ⟨g,k⟩

theorem Live.keyInj (pos : Positive C G) (i : Live B t) (j : Live B r) (h : t.key=r.key) :
    t=r := by
  have k := i.key.2
  rw [h] at k
  exact (B _).chain.single pos k j.key.2 h

theorem Live.arcInj (pos : Positive C G) (i : Live B t) (j : Live B r) (h : t.arc=r.arc) :
    t=r := by
  apply i.keyInj pos j
  obtain ⟨d,a⟩ := i
  obtain ⟨q,b⟩ := j
  have u := ((B d).chain.valid pos a).2
  have v := ((B q).chain.valid pos b).1
  obtain ⟨m,n⟩ := Prod.mk.inj h
  rw [m,n] at u
  obtain ⟨_,eq⟩ := u _ v
  exact (List.cons.inj eq).1.symm

structure Code (B : ∀ d, Row C G o d) (H : List (V × V)) (F : V × V → Piece V) : Prop where
  encode : ∀ t, Live B t → t.arc∈H ∧ F t.arc=t
  decode : ∀ e∈H, Live B (F e) ∧ (F e).arc=e

theorem encodeAll (B : ∀ d, Row C G o d) (pos : Positive C G)
    (nd : G.Nodup) (v : Within G vs) :
    ∃ H F, Code B H F ∧ H.Nodup ∧ Within H vs ∧ H.length=G.length := by
  have assign : ∀ e, ∃ t : Piece V, e∈G → Live B t ∧ t.key=e := by
    intro e
    by_cases i : e∈G
    · obtain ⟨t,a,b⟩ := ((B (o e)).keys e).mpr ⟨i,rfl⟩
      exact ⟨t,fun _ => ⟨⟨_,a⟩,b⟩⟩
    exact ⟨⟨e,[],e.2⟩,fun h => False.elim (i h)⟩
  let J := fun e => (assign e).choose
  have j : ∀ e∈G, Live B (J e) ∧ (J e).key=e := fun e => (assign e).choose_spec
  let H := G.map (fun e => (J e).arc)
  have dec : ∀ e, ∃ t : Piece V, e∈H → Live B t ∧ t.arc=e := by
    intro e
    by_cases i : e∈H
    · obtain ⟨u,a,rfl⟩ := List.mem_map.mp i
      exact ⟨J u,fun _ => ⟨(j _ a).1,rfl⟩⟩
    exact ⟨⟨e,[],e.2⟩,fun h => False.elim (i h)⟩
  let F := fun e => (dec e).choose
  have k : ∀ e∈H, Live B (F e) ∧ (F e).arc=e := fun e => (dec e).choose_spec
  refine ⟨H,F,⟨?_,k⟩,mapDistinct nd ?_,?_,List.length_map _⟩
  · intro t i
    have a := i.key.1
    have b := (j _ a).1.keyInj pos i (j _ a).2
    have m : t.arc∈H := List.mem_map.mpr ⟨_,a,congrArg Piece.arc b⟩
    exact ⟨m,(k _ m).1.arcInj pos i (k _ m).2⟩
  · intro e i q a eq
    have h := (j _ i).1.arcInj pos (j _ a).1 eq
    exact (j _ i).2.symm.trans ((congrArg Piece.key h).trans (j _ a).2)
  intro e i
  obtain ⟨⟨d,w⟩,h⟩ := k _ i
  have a := ((B d).chain.valid pos w).1.1
  rw [← h]
  rcases a.ends v with eq|g
  · have z := (v _ (Live.key (B:=B) ⟨d,w⟩).1).1
    exact ⟨z,show (F e).stop∈vs from eq ▸ z⟩
  exact g

end Bridge.Clean.Distance
