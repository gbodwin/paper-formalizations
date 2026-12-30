import Iteration
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


theorem row {r : ℕ} {left : X → V} {right : Y → V} {A : Finset (X × Y)}
    (B : Basis V left right A γ r) (sep : ∀ x y, left x≠right y) :
    Nonempty (Floor B 1) := by
  let H : V → ℕ := fun u => if ∃ y, u=right y then 1 else 0
  refine ⟨H,?_,?_,?_⟩
  · exact fun x => ite_eq_right (by rintro ⟨y,e⟩;exact sep x y e)
  · exact fun y => ite_eq_left ⟨y,rfl⟩
  intro f u v _
  unfold H near
  split_ifs <;> omega

def first (l : ℕ) (hg : 0<γ) (a : X ↪ V) (b : Y ↪ V)
    (sep : ∀ x y, a x≠b y) (A : Finset (X × Y)) (B : Basis V a b A γ 1) :
    Stage l γ 0 V X Y := by
  have e : dist l γ 0=γ := by simp [dist]
  have m : ∃ C : Basis V a b A (dist l γ 0) ((2*l-1)^0), C.mask=B.mask := by
    rw [e,pow_zero];exact ⟨B,rfl⟩
  let C := Classical.choose m
  exact ⟨a,b,sep,A,C,1,Classical.choice (row C sep),
    by omega,by rw [e,pow_zero,mul_one]⟩

def pairEdge (f : X × X → Prop) (x y : Bool × X) :=
  (x.1=false ∧ y.1=true ∧ f (x.2,y.2)) ∨ (x.1=true ∧ y.1=false ∧ f (y.2,x.2))
def value1 (z : X × X) (x : Bool × X) : ℕ :=
  if x.1 then if x.2=z.2 then 3 else 1 else if x.2=z.1 then 0 else 2

def complete (X : Type) [Fintype X] :
    Basis (Bool × X) (fun x => (false,x)) (fun y => (true,y)) Finset.univ 1 1 where
  mask := pairEdge
  sym f x y e := e.elim (fun ⟨u,v,h⟩ => Or.inr ⟨v,u,h⟩) (fun ⟨u,v,h⟩ => Or.inl ⟨v,u,h⟩)
  mono f g z x y e := e.elim (fun ⟨u,v,h⟩ => Or.inl ⟨u,v,z _ h⟩) (fun ⟨u,v,h⟩ => Or.inr ⟨u,v,z _ h⟩)
  safe f z _ e := .step (Or.inl ⟨rfl,rfl,e⟩)
  gap f z _ n w := by
    by_cases k : f z
    · have m := w.lower (fun x => if x.1 then 1 else 0)
        (fun x y _ => by split_ifs <;> omega)
      simpa [k] using m
    have m := w.lower (value1 z) (by
      intro x y e
      rcases e with ⟨u,v,e⟩|⟨u,v,e⟩
      · simp only [value1,u,v,Bool.false_eq_true,ite_false,ite_true]
        split_ifs <;> first | omega | simp_all
      simp only [value1,u,v,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> omega)
    simpa [k,value1] using m

def biclique (l m : ℕ) : Stage l 1 0 (Bool × Fin m) (Fin m) (Fin m) :=
  first l (by decide) ⟨fun x => (false,x),fun _ _ e => (Prod.mk.inj e).2⟩
    ⟨fun x => (true,x),fun _ _ e => (Prod.mk.inj e).2⟩
    (fun _ _ e => Bool.false_ne_true (Prod.mk.inj e).1) _ (complete _)
end Tower
end
