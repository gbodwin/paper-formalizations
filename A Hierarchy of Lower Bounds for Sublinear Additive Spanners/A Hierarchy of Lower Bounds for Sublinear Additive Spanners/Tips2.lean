import Main53
import Limit2
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


abbrev Tips (V : Type) (t : ℕ) := V × Fin (t+1)
def tailEdge (t : ℕ) (E : V → V → Prop) (x y : Tips V t) :=
  (x.2.val=0 ∧ y.2.val=0 ∧ E x.1 y.1) ∨
    (x.1=y.1 ∧ (x.2.val=y.2.val+1 ∨ y.2.val=x.2.val+1))

theorem contractTips {E : V → V → Prop} {x y : Tips V t} {n : ℕ}
    (w : Walk (tailEdge t E) x y n) :
    ∃ m, Walk E x.1 y.1 m ∧ m+x.2.val≤n+y.2.val := by
  induction w with
  | nil => exact ⟨_,.nil _,le_rfl⟩
  | step e =>
    rcases e with ⟨a,b,e⟩|⟨h,f⟩
    · exact ⟨_,.step e,by omega⟩
    exact ⟨0,by rw [h];exact .nil _,by omega⟩
  | join _ _ a b =>
    obtain ⟨_,p,h⟩ := a
    obtain ⟨_,q,g⟩ := b
    exact ⟨_,p.join q,by omega⟩

theorem climb (E : V → V → Prop) (x : V) (i : ℕ) (h : i≤t) :
    Walk (tailEdge t E) (x,⟨i,Nat.lt_succ_of_le h⟩) (x,0) i := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    have p := ih (by omega)
    have e : tailEdge t E (x,⟨i+1,Nat.lt_succ_of_le h⟩) (x,⟨i,by omega⟩) := Or.inr ⟨rfl,.inl rfl⟩
    simpa only [Nat.add_comm 1] using (Walk.step e).join p

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (B : Basis V left right A d r)
def tips (t : ℕ) : Basis (Tips V t) (fun x => (left x,Fin.last t))
    (fun y => (right y,0)) A (t+d) r where
  mask f := tailEdge t (B.mask f)
  sym f x y e := e.elim (fun p => Or.inl ⟨p.2.1,p.1,B.sym _ _ _ p.2.2⟩)
    (fun p => Or.inr ⟨p.1.symm,p.2.symm⟩)
  mono f g h x y e := e.imp (fun p => ⟨p.1,p.2.1,B.mono _ _ h _ _ p.2.2⟩) id
  safe f z h e := (climb (B.mask f) (left z.1) t le_rfl).join
    ((B.safe _ _ h e).map (fun x => (x,0)) (fun _ _ p => Or.inl ⟨rfl,rfl,p⟩))
  gap f z h n w := by
    obtain ⟨m,p,a⟩ := contractTips w
    have g := B.gap _ _ h m p
    simp at a; omega

theorem tipsSplit (u : splitMask B) (t : ℕ) : splitMask (tips B t) := by
  rintro f g h x y (⟨i,j,e⟩|w)
  · exact (u f g h _ _ e).imp (fun v => Or.inl ⟨i,j,v⟩) (fun v => Or.inl ⟨i,j,v⟩)
  exact Or.inl (Or.inr w)

end Tower
end
