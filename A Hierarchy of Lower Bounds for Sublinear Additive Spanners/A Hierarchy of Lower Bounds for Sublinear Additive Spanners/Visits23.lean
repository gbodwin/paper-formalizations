import Marked59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {Z : Type} (tag : V → Option Z)

def tagNext (t : ℕ) : Expanded F J t V → Option (Fin (2*l-1) × Site F J × Z)
  | .inr (.inl (i,x,u)) => (tag u).map (fun z => (i,x,z))
  | _ => none

def touched (E : V → V → Prop) (x y : V) (d : ℕ) (z : Z) :=
  ∃ u j, tag u=some z ∧ Trace E x y d j u

variable {E : V → V → Prop} {q : Query F J} [Inhabited V]
theorem touchNext (S : Setup F J P t h d E q)
    (rig : Rigid E (P.left q.a) (P.right q.b) d)
    (i : Fin (2*l-1)) (x : Site F J) (z : Z) :
    touched (tagNext F J tag t) (track F J P t E) (start F J t q.x)
      (last F J t (request F J q).2) (cost l t d) (i,x,z) ↔
    x=site F J q (i.val+1) ∧ touched tag E (P.left q.a) (P.right q.b) d z := by
  have g : 0 < i.val+1 := by omega
  have a : i.val+1<2*l := by omega
  have eq (v : V) : put F J t (i.val+1) x v=Sum.inr (Sum.inl (i,x,v)) := by
    rw [put,dite_eq_left ⟨g,a⟩];rfl
  constructor
  · rintro ⟨u,j,e,w⟩
    rcases u with _|⟨_,_,v⟩|_ <;> simp [tagNext] at e
    obtain ⟨b,rfl,rfl,rfl,rfl⟩ := e
    rw [← eq] at w
    obtain ⟨f,_,_,m⟩ := cellTrace F J P S g a w
    exact ⟨f,v,_,b,m⟩
  rintro ⟨f,v,j,b,c⟩
  refine ⟨put F J t (i.val+1) x v,timeAt t d (i.val+1) j,?_,?_⟩
  · simp [eq,tagNext,b]
  rw [f];exact liftTime F J P S rig g a c

def Tally {left : X → V} {right : Y → V} {A : Finset (X × Y)}
    (B : Basis V left right A d r) :=
  ∀ z ∈ A, ∃ U : Finset Z, U.card=r ∧
    ∀ b, b ∈ U ↔ touched tag (allEdges B) (left z.1) (right z.2) d b

omit [Inhabited V] in
theorem unitTally {left : X → V} {right : Y → V} {A : Finset (X × Y)}
    (B : Basis V left right A d 1) : Tally (fun _ => some ()) B := by
  intro z h
  refine ⟨{()},by simp,fun b => ⟨fun _ => ?_,fun _ => by simp⟩⟩
  exact ⟨_,0,rfl,traceOf (.nil _) (B.safe _ z h trivial) (zero_add _)⟩


variable
  {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y) (B : Basis V left right A d r)
variable (L : Floor B h)
  (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
  (hl : 2≤l) (ht : 0<t) (lo : h ≤ d) (slack : (2*l-1)*(d+2*r-h)≤2*t)
  (hr : 0<r) (hd : 0<d)

include hr hd in
theorem tallyNext (o : Orders B) (counts : Tally tag B) :
    Tally (tagNext F J tag t) (promote F J P p s B L lo slack a b hl ht) := by
  intro z m
  obtain ⟨q,rfl,g⟩ := selected F J p s m
  have e : Rigid (allEdges B) (P.left q.a) (P.right q.b) d := by rw [a,b];exact o _ g
  obtain ⟨U,c,hit⟩ := counts _ g
  let f := fun u : Fin (2*l-1) × Z => (u.1,site F J q (u.1.val+1),u.2)
  refine ⟨(Finset.univ ×ˢ U).image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective f from
        fun _ _ eq => Prod.ext (Prod.mk.inj eq).1 (Prod.mk.inj (Prod.mk.inj eq).2).2)]
    simp [c]
  rintro ⟨i,x,w⟩
  change _ ↔ touched _ (product F J P p s B t (fun _ => True)) _ _ _ _
  erw [allProduct,touchNext F J P tag (install F J P p s B L a b hl ht lo slack hr hd q g) e,a,b]
  simp [f,hit,child,eq_comm]
  exact and_comm

end Tower
end
