import Growth
import Sharp
set_option autoImplicit false
namespace Bridge.Thick
open Clean
abbrev Vec (d : Nat) := Fin d → Fin (d+1)
abbrev Axis (X : Type) (d : Nat) := X × Fin d × Vec d
abbrev Labels (X : Type) (d : Nat) := Sum Nat (Axis X d)
abbrev Points (X : Type) (d : Nat) := X × Vec d

variable {X : Type} {d : Nat}
def zero (d : Nat) : Vec d := fun _ => 0
def set (a : Vec d) (i : Fin d) (t : Fin (d+1)) : Vec d :=
  fun j => if j = i then t else a j

def line (q : Axis X d) (x : Points X d) : Prop :=
  x.1 = q.1 ∧ set x.2 q.2.1 0 = q.2.2

def alongAxis (q : Axis X d) (x y : Points X d) : Prop :=
  line q x ∧ line q y ∧ x.2 q.2.1 < y.2 q.2.1

def grid (d : Nat) (E : Edge Nat X) : Edge (Labels X d) (Points X d)
  | .inl p, x, y => x.2 = zero d ∧ y.2 = zero d ∧ E p x.1 y.1
  | .inr q, x, y => alongAxis q x y

def gridInc (d : Nat) (I : Nat → X → Prop) (valid : X → Prop) :
    Labels X d → Points X d → Prop
  | .inl p, x => x.2 = zero d ∧ I p x.1
  | .inr q, x => valid q.1 ∧ line q x

-- Only the finite set of used basepoints can host a grid.
def mesh (d : Nat) (E : Edge Nat X) (valid : X → Prop) : Edge (Labels X d) (Points X d)
  | .inl p, x, y => grid d E (.inl p) x y
  | .inr q, x, y => valid q.1 ∧ alongAxis q x y

variable {E : Edge Nat X} {I : Nat → X → Prop} {valid : X → Prop}

theorem axisEq {q : Axis X d} {x y : Points X d}
    (a : line q x) (b : line q y) (j : Fin d) (ne : j ≠ q.2.1) :
    x.2 j = y.2 j := by
  simpa [set,ne] using congrFun (a.2.trans b.2.symm) j

theorem meshSystem (h : System E I) (valid : X → Prop) (d : Nat) :
    System (mesh d E valid) (gridInc d I valid) := by
  constructor
  · intro p x a
    cases p with
    | inl p => exact h.irr a.2.2
    | inr q => exact (Nat.lt_irrefl _ a.2.2.2)
  · intro p x y z a b
    cases p with
    | inl p => exact ⟨a.1,b.2.1,h.trans a.2.2 b.2.2⟩
    | inr q => exact ⟨a.1,a.2.1,b.2.2.1,Nat.lt_trans a.2.2.2 b.2.2.2⟩
  · intro p x y a
    cases p with
    | inl p => exact ⟨⟨a.1,(h.support a.2.2).1⟩,⟨a.2.1,(h.support a.2.2).2⟩⟩
    | inr q => exact ⟨⟨a.1,a.2.1⟩,⟨a.1,a.2.2.1⟩⟩
  · intro p x y a b ne
    cases p with
    | inl p =>
      have diff : x.1 ≠ y.1 := fun e => ne (Prod.ext e (a.1.trans b.1.symm))
      exact (h.total a.2 b.2 diff).imp (fun c => ⟨a.1,b.1,c⟩) (fun c => ⟨b.1,a.1,c⟩)
    | inr q =>
      have diff : (x.2 q.2.1).val ≠ (y.2 q.2.1).val := by
        intro eq; apply ne
        apply Prod.ext (a.2.1.trans b.2.1.symm)
        funext j
        by_cases e : j = q.2.1
        · subst j; exact Fin.ext eq
        · exact axisEq a.2 b.2 j e
      exact (Nat.lt_or_gt_of_ne diff).imp (fun c => ⟨a.1,a.2,b.2,c⟩)
        (fun c => ⟨a.1,b.2,a.2,c⟩)

theorem coordinate {x y : Points X d} {p : Labels X d}
    (a : mesh d E valid p x y) (i : Fin d) : (x.2 i).val ≤ (y.2 i).val := by
  cases p with
  | inl p => rw [a.1,a.2.1]; exact Nat.le_refl _
  | inr q =>
    by_cases e : i = q.2.1
    · subst i; exact Nat.le_of_lt a.2.2.2
    · rw [axisEq a.2.1 a.2.2.1 i e]; exact Nat.le_refl _

def onBase (p : Labels X d) : Nat := p.elim id (fun _ => 0)

theorem meshFree {A : Nat → Nat → Prop} {B : Labels X d → Labels X d → Prop} {k : Nat}
    (free : Free E A k) (ord : ∀ p q, B (.inl p) (.inl q) → A p q) :
    Free (mesh d E valid) B k := by
  intro r m v e bound w
  have mono : ∀ t, t ≤ m → ∀ j, ((v 0).2 j).val ≤ ((v t).2 j).val := by
    intro t
    induction t with
    | zero => exact fun _ _ => Nat.le_refl _
    | succ t ih =>
      intro ht j
      exact Nat.le_trans (ih (by omega) j) (coordinate (w.step t ht) j)
  have nonbase : ∀ i, i < m → ∀ q, e i = .inr q →
      ((v 0).2 q.2.1).val < ((v m).2 q.2.1).val := by
    intro i hi q eq
    have step := w.step i hi
    rw [eq] at step
    have grow := Nat.lt_of_le_of_lt (mono i (by omega) q.2.1) (show
      ((v i).2 q.2.1).val < ((v (i+1)).2 q.2.1).val from step.2.2.2)
    have aux : ∀ t, i+1 ≤ t → t ≤ m → ((v 0).2 q.2.1).val < ((v t).2 q.2.1).val := by
      intro t
      induction t with
      | zero => intro _ _; omega
      | succ t ih =>
        intro h l
        by_cases c : t = i
        · subst t; exact grow
        exact Nat.lt_of_lt_of_le (ih (by omega) (by omega)) (coordinate (w.step t l) _)
    exact aux m hi (Nat.le_refl _)
  cases r with
  | inr r =>
    have a := w.river
    have h := w.pos
    have edge := w.step (m-1) (by omega)
    rw [show m-1+1 = m by omega] at edge
    cases eq : e (m-1) with
    | inl t =>
      rw [eq] at edge
      have g : ((v 0).2 r.2.1).val < ((v m).2 r.2.1).val := a.2.2.2
      rw [edge.2.1] at g
      exact Nat.not_lt_zero _ g
    | inr q =>
      rw [eq] at edge
      have ne := w.diff (m-1) (by omega)
      have diff : q.2.1 ≠ r.2.1 := by
        intro same
        apply ne
        rw [eq]
        apply congrArg Sum.inr
        refine Prod.ext (edge.2.2.1.1.symm.trans a.2.2.1.1) (Prod.ext same ?_)
        rw [← edge.2.2.1.2,← a.2.2.1.2,same]
      have g := nonbase _ (by omega : m-1 < m) q eq
      rw [axisEq a.2.1 a.2.2.1 _ diff] at g
      exact Nat.lt_irrefl _ g
  | inl r =>
    have a := w.river
    have base : ∀ i, i < m → e i = .inl (onBase (e i)) := by
      intro i hi
      cases eq : e i with
      | inl p => rfl
      | inr q =>
        have g := nonbase i hi q eq
        rw [a.2.1] at g; exact False.elim (Nat.not_lt_zero _ g)
    have steps : ∀ i, i < m → grid d E (.inl (onBase (e i))) (v i) (v (i+1)) := by
      intro i hi
      have z := w.step i hi
      rw [base i hi] at z
      exact z
    have corner : ∀ i, i ≤ m → (v i).2 = zero d := by
      intro i hi
      by_cases eq : i = m
      · subst i; exact a.2.1
      · exact (steps i (by omega)).1
    refine free (r := r) (v := fun i => (v i).1) (e := fun i => onBase (e i)) bound
      ⟨⟨w.pos,a.2.2,fun i hi => (steps i hi).2.2,?_,?_⟩,?_,?_⟩
    · intro i hi; apply ord; rw [← base i hi]; exact w.prior i hi
    · intro i hi eq; apply w.diff i hi; rw [base i hi,eq]
    · intro i j lt le eq
      exact w.nodes i j lt le (Prod.ext eq ((corner i (by omega)).trans (corner j le).symm))
    · intro i j lt le eq
      apply w.paths i j lt le
      exact (base i (by omega)).trans ((congrArg Sum.inl eq).trans (base j le).symm)
end Bridge.Thick
