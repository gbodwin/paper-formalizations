import BackCheck
set_option autoImplicit false
namespace Bridge.Clean.Hop.Reverse
open Dye Core Time.Nest.Scale
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T w : Nat}
  {R : V → V → Prop} {f : P → V → Nat} {r q : P} {x y z : V} {l : List P}


namespace Four
def jumps (r x y : Nat) :=
  (r=0 ∧ ((x=2 ∧ y=3) ∨ (x=0 ∧ y=1) ∨ (2≤x ∧ x≤3 ∧ y≤1))) ∨
  (r=1 ∧ x=1 ∧ y=2) ∨ (r=2 ∧ x=0 ∧ y=3)

def points : Rows Nat Nat :=
  [(0,2),(0,3),(0,0),(0,1),(1,1),(1,2),(2,0),(2,3)]

def cut (r x : Nat) := if r=0 ∧ 2≤x then 1 else 0

theorem data : Data jumps points (List.range 3) (List.range 4) := by
  have live : ∀ r x, inc points r x ↔
      (r=0 ∧ x≤3) ∨ (r=1 ∧ 1≤x ∧ x≤2) ∨ (r=2 ∧ (x=0 ∨ x=3)) := by
    intro r x
    by_cases a : r=0
    · subst r; simp [inc,points]; omega
    by_cases b : r=1
    · subst r; simp [inc,points]; omega
    by_cases c : r=2
    · subst r; simp [inc,points]
    simp [inc,points,a,b,c]
  refine ⟨⟨?_,?_,?_,?_⟩,by decide,List.nodup_range,List.nodup_range,?_,?_⟩
  · unfold jumps; intros; omega
  · intro r x y z a b; unfold jumps at *; rcases a with a|a|a <;> obtain ⟨rfl,_⟩ := a <;> simp at * <;> omega
  · intro r x y e; rw [live,live]; unfold jumps at e; omega
  · intro r x y a b ne; rw [live] at a b; unfold jumps; rcases a with a|a|a <;> obtain ⟨rfl,_⟩ := a <;> simp at * <;> omega
  · rintro ⟨r,x⟩ h; have := (live r x).mp h; exact List.mem_range.mpr (show r<3 by omega)
  rintro ⟨r,x⟩ h; have := (live r x).mp h; exact List.mem_range.mpr (show x<4 by omega)

theorem free (k : Nat) : Free jumps (· < ·) k := by
  intro r m v e _ w
  have a := w.river
  have b := w.step 0 w.pos
  have c : e 0 < r := w.prior 0 w.pos
  have p := w.pos
  have last := w.step (m-1) (by omega)
  rw [show m-1+1=m by omega] at last
  have t : e (m-1)<r := w.prior _ (by omega)
  change jumps (e 0) (v 0) (v 1) at b
  unfold jumps at a b last
  by_cases one : m=1
  · subst m; rcases a with a|a|a <;> omega
  have dif := w.paths 0 (m-1) (by omega) (by omega)
  rcases a with a|a|a <;> omega

theorem acyclic : DAG (child jumps cut) := by
  refine ⟨id,?_⟩
  rintro ⟨r,c⟩ x y ⟨a,b,d⟩
  simp [cut,jumps] at *
  split at b <;> split at d <;> omega

theorem notSeparated : ¬ Separated (child jumps cut) (ordered (· < ·)) := by
  intro sep
  apply sep (r:=(2,0)) (x:=0) (y:=3) (by simp [child,jumps,cut])
  have a : Prior (child jumps cut) (ordered (· < ·)) (2,0) 0 1 :=
    .step (q:=(0,0)) .same (.inl (by decide)) (by simp [child,jumps,cut])
  have b : Prior (child jumps cut) (ordered (· < ·)) (2,0) 0 2 :=
    .step (q:=(1,0)) a (.inl (by decide)) (by simp [child,jumps,cut])
  exact .step (q:=(0,1)) b (.inl (by decide)) (by simp [child,jumps,cut])

theorem obstruction : ¬ NoReturn jumps cut :=
  fun h => notSeparated (intrinsic data Thick.natStrict (free _) h)

end Four

end Bridge.Clean.Hop.Reverse
