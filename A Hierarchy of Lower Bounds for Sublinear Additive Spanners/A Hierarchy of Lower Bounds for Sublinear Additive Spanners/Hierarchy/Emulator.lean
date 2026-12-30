import Hierarchy.HighSpanner
set_option autoImplicit false
namespace Hierarchy.Upper.Emulator
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {x y z : V} {D E : Edges V} {n m : ℕ}

/-- Each usable stored pair has weight exactly the original distance.
Other entries can be discarded. -/
inductive Travel (G : Graph V) (D : Edges V) : V → V → ℕ → Prop
  | nil (x : V) : Travel G D x x 0
  | edge {x y : V} {i : ℕ} : x ≠ y → arc D x y → Shortest G x y i → Travel G D x y i
  | join {x y z : V} {i j : ℕ} : Travel G D x y i → Travel G D y z j → Travel G D x z (i+j)

theorem Travel.sound (w : Travel G D x y n) : Walk G.adj x y n := by
  induction w with
  | nil => exact .nil _
  | edge _ _ e => exact e.1
  | join _ _ ih jh => exact ih.join jh

theorem Travel.rev (w : Travel G D x y n) : Travel G D y x n := by
  induction w with
  | nil => exact .nil _
  | edge a b e =>
    exact .edge a.symm b.symm ⟨e.1.rev.mono (fun _ _ h => G.symm h),
      fun _ p => e.2 _ (p.rev.mono (fun _ _ h => G.symm h))⟩
  | join _ _ ih jh => rw [Nat.add_comm];exact jh.join ih

def Route (G : Graph V) (D : Edges V) (x y : V) (n : ℕ) := ∃ i, Travel G D x y i ∧ i ≤ n
theorem Route.refl (G : Graph V) (D : Edges V) (x : V) : Route G D x x 0 :=
  ⟨_,.nil _,le_rfl⟩
theorem Route.weaken (h : Route G D x y n) (l : n ≤ m) : Route G D x y m := by
  obtain ⟨i,w,g⟩ := h
  exact ⟨i,w,g.trans l⟩
theorem Route.flip (h : Route G D x y n) : Route G D y x n := by
  obtain ⟨i,w,l⟩ := h
  exact ⟨i,w.rev,l⟩
theorem Route.trans (h : Route G D x y n) (g : Route G D y z m) : Route G D x z (n+m) := by
  obtain ⟨i,w,l⟩ := h
  obtain ⟨j,u,k⟩ := g
  exact ⟨_,w.join u,Nat.add_le_add l k⟩
theorem Route.lift (h : Route G D x y n) : Near G x y n := by
  obtain ⟨i,w,l⟩ := h
  exact ⟨i,w.sound,l⟩
theorem direct (a : arc D x y) (h : Near G x y n) : Route G D x y n := by
  by_cases b : x=y
  · subst y; exact (Route.refl _ _ _).weaken (Nat.zero_le _)
  obtain ⟨i,l,w⟩ := h.min
  exact ⟨_,.edge b a w,l⟩

theorem includeBase (inc : E ⊆ D) (h : Near (subgraph G E) x y n) : Route G D x y n := by
  obtain ⟨i,w,l⟩ := h
  apply Route.weaken _ l
  clear l
  induction w with
  | nil => exact .refl _ _ _
  | step e => exact direct (mono inc _ _ e).2 (AdjNear e.1)
  | join _ _ ih jh => exact ih.trans jh

def Hit (G : Graph V) (D : Edges V) (A : Set V) (I : ℕ) (x : V) := ∃ u ∈ A, Route G D x u I

theorem Hit.more {A : Set V} (h : Hit G D A n x) (l : n ≤ m) : Hit G D A m x := by
  obtain ⟨u,g,p⟩ := h
  exact ⟨_,g,p.weaken l⟩

def Pivot (G : Graph V) (D : Edges V) (B : Set V) :=
  ∀ x v n, v ∈ B → Near G x v n → Hit G D B n x

variable [Fintype V]
structure Plan (G : Graph V) (D : Edges V) (K γ : ℕ) where
  A : ℕ → Set V
  top : A (K+1) = ∅
  base : ∀ x y n, Walk G.adj x y n → n ≤ 1 → Route G D x y n ∨
    (Hit G D (A 1) γ x ∧ Hit G D (A 1) γ y)
  pivot : ∀ i, 1 ≤ i → i ≤ K+1 → Pivot G D (A i)
  link : ∀ i, 1 ≤ i → i ≤ K → pairs G (A i) (A (i+1)) ⊆ D

end
end Hierarchy.Upper.Emulator
