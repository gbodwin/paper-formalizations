import BitTape
import Game

namespace Steal.Single
abbrev Dir := Option Bool
structure Head (A : Type) where
  cells : Int → A
  pos : Int
variable {A : Type}
def Head.get (s : Head A) := s.cells s.pos
def move (x : Int) : Dir → Int
| none => x
| some true => x+1
| some false => x-1
def Head.edit (s : Head A) (a : A) (d : Dir) : Head A :=
  ⟨fun i => if i = s.pos then a else s.cells i,move s.pos d⟩
def Head.shift (s : Head A) (d : Dir) : Head A := ⟨s.cells,move s.pos d⟩
theorem unchanged (s : Head A) (d : Dir) : s.edit s.get d = s.shift d := by
  unfold Head.edit Head.shift
  congr 1
  funext i
  split
  · subst i; rfl
  · rfl

/-- One head on one two-way tape. None means halt. -/
structure Machine (A : Type) where
  Q : Type
  states : List Q
  complete : Steal.Covers states
  start : Q
  delta : Q → A → Option (Q × A × Dir)
abbrev State (m : Machine A) := m.Q × Head A

variable {m : Machine A} {s t u : State m} {i j : Nat}
inductive Walk (m : Machine A) : State m → State m → Nat → Prop
| stop {s n} : Walk m s s n
| step {s t q a d n} : m.delta s.1 s.2.get = some (q,a,d) →
    Walk m (q,s.2.edit a d) t n → Walk m s t (n+1)
theorem Walk.chain (h : Walk m s t i) (k : Walk m t u j) : Walk m s u (i+j) := by
  induction h with
  | @stop s n =>
    induction k with
    | stop => exact .stop
    | step e _ ih => rw [Nat.add_succ]; exact .step e ih
  | step e _ ih => rw [Nat.succ_add]; exact .step e (ih k)
theorem Walk.more (h : Walk m s t i) (l : i ≤ j) : Walk m s t j := by
  have z := h.chain (Walk.stop (n := j-i))
  rwa [Nat.add_sub_of_le l] at z

inductive Block (A : Type)
| act (f : A → A) (d : Dir)
| seq (a b : Block A)
| cond (p : A → Bool) (a b : Block A)
| loop (p : A → Bool) (a : Block A)

inductive Exec : Block A → Head A → Head A → Nat → Prop
| act {f d s} : Exec (.act f d) s (s.edit (f s.get) d) 1
| seq {a b s t u i j} : Exec a s t i → Exec b t u j → Exec (.seq a b) s u (i+j)
| yes {p a b s t i} : p s.get = true → Exec a s t i → Exec (.cond p a b) s t (i+1)
| no {p a b s t i} : p s.get = false → Exec b s t i → Exec (.cond p a b) s t (i+1)
| done {p a s} : p s.get = false → Exec (.loop p a) s s 1
| again {p a s t u i j} : p s.get = true → Exec a s t i → Exec (.loop p a) t u j →
    Exec (.loop p a) s u (i+j+1)
| more {b s t i j} : Exec b s t i → i ≤ j → Exec b s t j

abbrev Instr (A : Type) := A → Nat × A × Dir
def Block.size : Block A → Nat
| .act .. => 1
| .seq a b => a.size + b.size
| .cond _ a b => a.size + b.size + 1
| .loop _ a => a.size + 1

def branch (p : A → Bool) (yes no : Nat) : Instr A :=
  fun x => (if p x then yes else no,x,none)
def assembly : Block A → Nat → Nat → List (Instr A)
| .act f d,_,y => [fun x => (y,f x,d)]
| .seq a b,i,y => assembly a i (i+a.size) ++ assembly b (i+a.size) y
| .cond p a b,i,y => branch p (i+1) (i+1+a.size) ::
    (assembly a (i+1) y ++ assembly b (i+1+a.size) y)
| .loop p a,i,y => branch p (i+1) y :: assembly a (i+1) i
theorem asmLen (b : Block A) (i y : Nat) : (assembly b i y).length = b.size := by
  induction b generalizing i y <;> simp [assembly, *,Block.size]

/-- The code may be linked into any machine implementing these instructions. -/
def Linked (m : Machine A) (pc : Nat → m.Q) (i : Nat) (code : List (Instr A)) :=
  ∀ k f, code[k]? = some f → ∀ x,
    m.delta (pc (i+k)) x = some (pc (f x).1,(f x).2)

variable {pc : Nat → m.Q} {l r : List (Instr A)} {f : Instr A}
theorem Linked.split (h : Linked m pc i (l++r)) :
    Linked m pc i l ∧ Linked m pc (i+l.length) r := by
  constructor
  · intro k g e
    apply h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
    exact e
  · intro k g e
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact e

theorem Linked.pop (h : Linked m pc i (f::r)) :
    (∀ x, m.delta (pc i) x = some (pc (f x).1,(f x).2)) ∧ Linked m pc (i+1) r := by
  refine ⟨h 0 f rfl,?_⟩
  intro k g e
  rw [Nat.add_assoc,Nat.add_comm 1 k]
  exact h (k+1) g e

theorem branchStep {a b : Nat} {p : A → Bool} {s t : Head A} {n : Nat}
    (h : Linked m pc i (branch p a b :: r))
    (e : Walk m (pc (if p s.get then a else b),s) (pc j,t) n) :
    Walk m (pc i,s) (pc j,t) (n+1) := by
  apply Walk.step (h.pop.1 s.get)
  change Walk m (_,s.edit s.get none) _ _
  rw [unchanged]
  exact e

theorem compile {a : Block A} {x y : Head A} {n : Nat} (e : Exec a x y n)
    (h : Linked m pc i (assembly a i j)) : Walk m (pc i,x) (pc j,y) n := by
  induction e generalizing i j with
  | act => exact .step (h.pop.1 _) .stop
  | seq _ _ ih jh =>
    rw [assembly] at h
    obtain ⟨u,v⟩ := h.split
    rw [asmLen] at v
    exact (ih u).chain (jh v)
  | yes g _ ih =>
    rw [assembly] at h
    apply branchStep h
    rw [ite_eq_left g]
    exact ih h.pop.2.split.1
  | no g _ ih =>
    rw [assembly] at h
    apply branchStep h
    simp only [g,Bool.false_eq_true,↓reduceIte]
    have z := h.pop.2.split.2
    rw [asmLen] at z
    exact ih z
  | done g =>
    rw [assembly] at h
    apply branchStep h
    simp only [g,Bool.false_eq_true,↓reduceIte]
    exact .stop
  | again g _ _ ih jh =>
    have h' := h
    rw [assembly] at h
    apply branchStep h
    rw [ite_eq_left g]
    exact (ih h.pop.2).chain (jh h')
  | more _ le ih => exact (ih h).more le
end Steal.Single
