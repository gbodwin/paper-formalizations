import SymPhysical
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def readable (w : ℕ) (s : Store) (A : MatrixQ n) :=
  Level.Sized w (Compact.matrix A) ∧ table w (Compact.matrix A) = s ∧
    ∀ i j : Fin n, At (Compact.matrix A) (i.val*n+j.val) (A (i,j))
theorem readMatrix (h : safe w A) : readable w (mcode w A) A := by
  refine ⟨?_,Compact.matrix_eq _ _,?_⟩
  · intro x hx
    obtain ⟨i,_,v⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
    exact h (i,j)
  · intro i j
    exact At.flat (fun i => Addr.row fun j => A (i,j)) (x:=i) (by simp [At])
      (by simp [Addr.row]) (atRange (fun j => A (i,j)) j)
theorem uniqueMatrix {s : Store} (h : readable w s A) (g : readable w s F) : A = F := by
  have eq := numeric h.1 g.1 (h.2.1.trans g.2.1.symm)
  funext ⟨i,j⟩
  have u := h.2.2 i j
  rw [eq] at u
  exact Option.some.inj (u.symm.trans (g.2.2 i j))
open Algorithmic
def describes (w : ℕ) (p : Saved) (A : MatrixQ n) (D : Machine.Record n) : Prop :=
  let s := p.2.2.2.2.2.2.2
  p.1 = D.len ∧ p.2.1 = n ∧
  Level.Sized w (Addr.row D.weights) ∧ p.2.2.2.1 = vcode w D.weights ∧
  readable w p.2.2.2.2.1 A ∧ readable w p.2.2.2.2.2.1 (result D.t) ∧
  readable w p.2.2.2.2.2.2.1 (leftover A D) ∧
  Level.Sized w (halves D) ∧ s.2.1 = table w (halves D) ∧ s.2.2.2 = table w (halves D) ∧
    ∀ i : Fin D.len,
      rowAt s.1 n i.val (copyCut (Machine.output D) (true,i)) ∧
      rowAt s.2.2.1 n i.val (copyCut (Machine.output D) (false,i)) ∧
      ∀ u : Bool, ((halves D)[i.val]'(by simp [halves]):ℝ) = Algorithmic.half (Machine.output D) (u,i)
theorem describesSaved {D : Machine.Record n} (h : fitted w A D) (j : ℕ) (τ : ℚ) :
    describes w (saved w j τ A D) A D := by
  refine ⟨rfl,rfl,?_,rfl,readMatrix h.2.2.1,readMatrix h.2.2.2.1,readMatrix h.2.2.2.2,streamMeaning h⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact h.1 i
end GraphRegularity.Gate.Trial.Symmetric
