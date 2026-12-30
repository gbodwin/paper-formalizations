import Label59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {x y u v : V} {i j m n : ℕ}

theorem endZero (w : Walk E x y 0) : x=y :=
  ((splitLast w).resolve_right (by rintro ⟨_,_,_,_,e⟩;omega)).1

theorem traceOne (w : Trace E x y 1 j u) : (j=0 ∧ x=u) ∨ (j=1 ∧ y=u) := by
  obtain ⟨a,p,q⟩ := w
  by_cases b : j=0
  · exact Or.inl ⟨b,endZero (b ▸ p)⟩
  rw [show 1-j=0 by omega] at q
  exact Or.inr ⟨by omega,(endZero q).symm⟩

theorem rigidOne : Rigid E x y 1 := by
  intro i u v a b
  rcases traceOne a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases traceOne b with ⟨f,g⟩|⟨f,g⟩ <;> first | contradiction | exact g

def direct (X : Type) : Keys X X (Bool × X) := fun z u v =>
  (u=(false,z.1) ∧ v=(true,z.2)) ∨ (v=(false,z.1) ∧ u=(true,z.2))

theorem matchDirect (X : Type) [Fintype X] : Matches (complete X) (direct X) := by
  refine ⟨fun _ _ => rigidOne,fun _ _ _ h => Or.symm h,fun _ _ _ _ => Finset.mem_univ _,?_,?_⟩
  · intro z u v k
    have h : Follows (allEdges (complete X)) (false,z.1) (true,z.2) 1 (false,z.1) (true,z.2) :=
      following (.nil _) (Or.inl ⟨rfl,rfl,trivial⟩) (.nil _) rfl
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl h
    exact Or.inr h
  rintro f ⟨_|_,a⟩ ⟨_|_,b⟩ <;> change pairEdge f _ _ ↔ pairEdge (fun _ => True) _ _ ∧ _
  all_goals simp [pairEdge,direct,Prod.forall]

theorem edgeAt (w : Walk E x y d) (h : j<d) :
    ∃ u v, Trace E x y d j u ∧ Trace E x y d (j+1) v ∧ E u v := by
  obtain ⟨v,_,p,s⟩ := divideTrace w (show j+1≤d from h)
  obtain ⟨u,m,r,e,b⟩ := (splitLast p).resolve_left (fun k => by omega)
  obtain rfl := Nat.succ.inj b
  exact ⟨_,_,traceOf r ((Walk.step e).join s) (by omega),traceOf p s (by omega),e⟩

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y) (B : Basis V left right A d r)

variable (K : Keys X Y V) (M : Matches B K)

include M in
theorem privateStep {z w} (h : z ∈ A) {u v} (k : K w u v)
    (c : Uses (allEdges B) (left z.1) (right z.2) d u v) : w=z := by
  let f : X × Y → Prop := fun a => a=z
  have both {a b} (g : Follows (allEdges B) (left z.1) (right z.2) d a b) :
      B.mask f a b := by
    obtain ⟨j,p,q⟩ := g
    obtain ⟨m,n,i,r,e⟩ := edgeAt (B.safe f z h rfl) q.1
    have mono := B.mono f (fun _ => True) (fun _ _ => trivial)
    have ext {j c} (s : Trace (B.mask f) (left z.1) (right z.2) d j c) :
        Trace (allEdges B) (left z.1) (right z.2) d j c :=
      ⟨s.1,s.2.1.mono mono,s.2.2.mono mono⟩
    rw [M.order z h _ _ _ p (ext i),M.order z h _ _ _ q (ext r)]
    exact e
  exact ((M.cuts f _ _).mp (c.elim both (fun e => B.sym f _ _ (both e)))).2 w k

include M in
theorem privateKey {z w} {u v} (a : K z u v) (b : K w u v) : w=z :=
  privateStep B K M (M.valid _ _ _ a) b (M.occurs _ _ _ a)

end Tower
end
