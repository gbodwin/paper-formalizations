import Directed.EmitBatch
namespace Directed.Emit
open Online Fair
variable {X Y D : Type}

abbrev Journal (D X : Type) := Tape → List D × Result X

def pureOut (x : X) : Journal D X := fun t => ([],some (x,t))
def random (c : Code X) : Journal D X := fun t => ([],pull t c)
def record (d : D) (u : Journal D X) : Journal D X := fun t =>
  let z := u t
  (d::z.1,z.2)
def follow (u : Journal D X) (g : X → Journal D Y) : Journal D Y := fun t =>
  let z := u t
  match z.2 with
  | none => (z.1,none)
  | some (x,t') =>
    let v := g x t'
    (z.1 ++ v.1,v.2)

structure Faithful (Good : D → Prop) (u : Journal D X) (c : Code X) (m : ℕ) : Prop where
  same : ∀ t, (u t).2 = pull t c
  bound : ∀ t, (u t).1.length ≤ m
  valid : ∀ t d, d ∈ (u t).1 → Good d

variable {Good : D → Prop} {u : Journal D X} {c : Code X} {g : X → Journal D Y}
    {f : X → Code Y} {m n : ℕ}

theorem pure_ok (x : X) (m : ℕ) : Faithful Good (pureOut x) (.emit x) m :=
  ⟨fun t => by cases t <;> rfl,fun _ => Nat.zero_le _,fun _ _ h => nomatch h⟩

theorem random_ok (c : Code X) : Faithful Good (random c) c 0 :=
  ⟨fun _ => rfl,fun _ => le_rfl,fun _ _ h => nomatch h⟩

theorem Faithful.add (e : Faithful Good u c m) {d : D} (h : Good d) :
    Faithful Good (record d u) c (m+1) := by
  refine ⟨e.same,fun t => Nat.succ_le_succ (e.bound t),?_⟩
  intro t x hx
  rcases List.mem_cons.mp hx with rfl | p
  · exact h
  exact e.valid t _ p

theorem Faithful.bind (e : Faithful Good u c m) (h : ∀ x, Faithful Good (g x) (f x) n) :
    Faithful Good (follow u g) (c.bind f) (m+n) := by
  constructor
  · intro t
    rw [pull_bind,← e.same]
    simp only [follow]
    cases (u t).2 with
    | none => rfl
    | some p => exact (h p.1).same p.2
  · intro t
    simp only [follow]
    cases (u t).2 with
    | none => exact (e.bound t).trans (Nat.le_add_right ..)
    | some p =>
      rw [List.length_append]
      exact Nat.add_le_add (e.bound t) ((h p.1).bound p.2)
  intro t d
  simp only [follow]
  cases (u t).2 with
  | none => exact e.valid t d
  | some p =>
    intro hd
    exact (List.mem_append.mp hd).elim (e.valid t d) ((h p.1).valid p.2 d)

theorem toss (c : Code X) (h : ∀ x, Faithful Good (g x) (f x) n) :
    Faithful Good (follow (random c) g) (c.bind f) n := by
  simpa only [zero_add] using (random_ok c).bind h
end Directed.Emit
