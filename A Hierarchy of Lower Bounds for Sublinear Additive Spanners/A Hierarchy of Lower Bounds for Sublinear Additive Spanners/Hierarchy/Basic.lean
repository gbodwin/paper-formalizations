import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Unweighted undirected graphs. We orient each edge from low to high.
The route invariant is existence after deleting *every other* critical set.
Bonus potentials will certify distances even against walks that backtrack. -/
set_option autoImplicit false
namespace Hierarchy
variable {V P Q : Type} {d t : ℕ}

inductive Walk (R : V → V → Prop) : V → V → ℕ → Prop where
  | nil (x) : Walk R x x 0
  | step {x y} : R x y → Walk R x y 1
  | join {x y z i j} : Walk R x y i → Walk R y z j → Walk R x z (i+j)

namespace Walk
variable {R S : V → V → Prop} {x y : V} {n : ℕ}

theorem map (w : Walk R x y n) {W : Type} {U : W → W → Prop} (f : V → W)
    (h : ∀ a b, R a b → U (f a) (f b)) : Walk U (f x) (f y) n := by
  induction w with
  | nil => exact .nil _
  | step e => exact .step (h _ _ e)
  | join _ _ ih jh => exact .join ih jh

theorem mono (w : Walk R x y n) (h : ∀ a b, R a b → S a b) : Walk S x y n :=
  w.map id h

theorem rev (w : Walk R x y n) : Walk (fun a b => R b a) y x n := by
  induction w with
  | nil => exact .nil _
  | step e => exact .step e
  | join _ _ ih jh => rw [Nat.add_comm]; exact .join jh ih

theorem lower (w : Walk R x y n) (f : V → ℕ) (h : ∀ a b, R a b → f b ≤ f a + 1) :
    f y ≤ f x + n := by
  induction w with
  | nil => omega
  | step e => exact h _ _ e
  | join _ _ ih jh => omega
end Walk

def safe (E : V → V → Prop) (mark : Q → V → V → Prop) (q : Q) (x y : V) :=
  E x y ∧ ∀ p, mark p x y → p = q

structure Block (P Q V : Type) (d t : ℕ) where
  port : Bool → P → V
  ask : Q → Bool → P
  edge : V → V → Prop
  mark : Q → V → V → Prop
  level : V → ℕ
  bonus : Q → V → ℕ
  bounded : ∀ x, level x ≤ d
  ends : ∀ b a, level (port b a) = if b then d else 0
  rises : ∀ x y, edge x y → level y = level x + 1
  exclusive : ∀ p q x y, mark p x y → mark q x y → p = q
  route : ∀ q, Walk (safe edge mark q) (port false (ask q false)) (port true (ask q true)) d
  cap : ∀ q x, bonus q x ≤ t
  atEnds : ∀ q b, bonus q (port b (ask q b)) = if b then t else 0
  drop : ∀ q x y, edge x y → ¬mark q x y →
    bonus q y ≤ bonus q x ∧ bonus q x ≤ bonus q y + 1

namespace Block

variable (B : Block P Q V d t)

def atPort (q : Q) (b : Bool) := B.port b (B.ask q b)
def keep (A : Q → Prop) (x y : V) := B.edge x y ∧ ∀ q, B.mark q x y → A q
def graph (A : Q → Prop) (x y : V) := B.keep A x y ∨ B.keep A y x
def full := B.graph (fun _ => True)

theorem symm (A : Q → Prop) {x y : V} (h : B.graph A x y) : B.graph A y x := h.symm

theorem loopless (A : Q → Prop) (x : V) : ¬B.graph A x x := by
  rintro (⟨e,_⟩|⟨e,_⟩) <;> have := B.rises _ _ e <;> omega

theorem exactWalk {q : Q} {A : Q → Prop} (h : A q) :
    Walk (B.graph A) (B.atPort q false) (B.atPort q true) d := by
  apply (B.route q).mono
  exact fun _ _ e => Or.inl ⟨e.1, fun p m => (e.2 p m).symm ▸ h⟩

theorem lower {A : Q → Prop} {q : Q} {n : ℕ}
    (w : Walk (B.graph A) (B.atPort q false) (B.atPort q true) n) : d ≤ n := by
  have h := w.lower B.level (by
    rintro x y (⟨e,_⟩|⟨e,_⟩) <;> have := B.rises _ _ e <;> omega)
  simpa [atPort, B.ends] using h

theorem gap {A : Q → Prop} {q : Q} (h : ¬A q) {n : ℕ}
    (w : Walk (B.graph A) (B.atPort q false) (B.atPort q true) n) :
    d + 2*t ≤ n := by
  have l := w.lower (fun x => B.level x + 2 * B.bonus q x) (by
    rintro x y (⟨e,m⟩|⟨e,m⟩) <;> have := B.rises _ _ e <;>
      have := B.drop q _ _ e (fun b => h (m q b)) <;> omega)
  simpa [atPort, B.ends, B.atEnds] using l

/-- K_{p,p}. Delete just the queried edge. The bonus is one on all
left vertices except the source, and only at the target on the right. -/
noncomputable def clique (P : Type) : Block P (P × P) (Bool × P) 1 1 := by
  classical
  refine {
    port := Prod.mk
    ask := fun q b => if b then q.2 else q.1
    edge := fun x y => x.1 = false ∧ y.1 = true
    mark := fun q x y => (x.2,y.2) = q
    level := fun x => if x.1 then 1 else 0
    bonus := fun q x => if (if x.1 then x.2 = q.2 else x.2 ≠ q.1) then 1 else 0
    bounded := by intro x; split <;> omega
    ends := by intros; rfl
    rises := by rintro x y ⟨hx,hy⟩; simp [hx,hy]
    exclusive := by intro _ _ _ _ h g; exact h.symm.trans g
    route := by intro q; exact .step ⟨⟨rfl,rfl⟩, fun _ m => m.symm⟩
    cap := by intros; split <;> split <;> omega
    atEnds := by intro q b; cases b <;> simp
    drop := ?_ }
  rintro ⟨a,b⟩ ⟨s,x⟩ ⟨u,y⟩ ⟨rfl,rfl⟩ h
  simp at h ⊢
  by_cases hx : x = a
  · simp [hx, h hx]
  · simp [hx]; split <;> omega
end Block
end Hierarchy
