import Private59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {q : Query F J} {i j m n : ℕ}
  [Inhabited V] (S : Setup F J P t h d E q)

include S in
theorem pullStep (g : 0 < i) (a : i<2*l) {x : Site F J} {u v : V}
    (f : Follows (track F J P t E) (start F J t q.x) (last F J t (request F J q).2) (cost l t d)
      (put F J t i x u) (put F J t i x v)) :
    x=site F J q i ∧ Uses E (P.left q.a) (P.right q.b) d u v := by
  obtain ⟨j,r,s⟩ := f
  obtain ⟨e,b,_,z⟩ := cellTrace F J P S g a r
  obtain ⟨_,_,c,w⟩ := cellTrace F J P S g a s
  refine ⟨e,?_⟩
  by_cases y : i%2=0
  · rw [ite_eq_left y,show i*(t+d)-j=i*(t+d)-(j+1)+1 by omega] at z
    rw [ite_eq_left y] at w
    exact Or.inr ⟨_,w,z⟩
  rw [ite_eq_right y] at z
  rw [ite_eq_right y,show j+1-arrival t d i=j-arrival t d i+1 by omega] at w
  exact Or.inl ⟨_,z,w⟩

include S in
theorem pathCell (rig : Rigid E (P.left q.a) (P.right q.b) d)
    (g : 0 < i) (a : i<2*l) {x : Site F J} {u v : V} :
    Uses (track F J P t E) (start F J t q.x) (last F J t (request F J q).2) (cost l t d)
      (put F J t i x u) (put F J t i x v) ↔
    x=site F J q i ∧ Uses E (P.left q.a) (P.right q.b) d u v := by
  constructor
  · rintro (e|e)
    · exact pullStep F J P S g a e
    exact ⟨(pullStep F J P S g a e).1,Or.symm (pullStep F J P S g a e).2⟩
  rintro ⟨rfl,e|e⟩
  · exact liftFollows F J P S rig g a e
  exact Or.symm (liftFollows F J P S rig g a e)

theorem onePath {u v : Bool × X} {z : X × X} [Fintype X] :
    Uses (allEdges (complete X)) (false,z.1) (true,z.2) 1 u v ↔ direct X z u v := by
  refine ⟨?_,(matchDirect X).occurs z u v⟩
  have go {a b} (g : Follows (allEdges (complete X)) (false,z.1) (true,z.2) 1 a b) :
      a=(false,z.1) ∧ b=(true,z.2) := by
    obtain ⟨k,x,y⟩ := g
    rcases traceOne x with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rcases traceOne y with ⟨_,rfl⟩|⟨_,rfl⟩ <;> first | omega | exact ⟨rfl,rfl⟩
  exact fun e => e.imp go go

end Tower
end
