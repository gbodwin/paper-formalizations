import Directed.OnlineRead
namespace Directed.Online
open Fair
variable {X Y : Type} {m n : ℕ}
abbrev Runner (X : Type) := Tape → ℕ × Result X

def done (x : X) : Runner X := fun t => (0,some (x,t))
def sample (c : Code X) : Runner X := fun t => (0,pull t c)
def tick (n : ℕ) (u : Runner X) : Runner X := fun t =>
  let z := u t
  (n+z.1,z.2)
def chain (u : Runner X) (g : X → Runner Y) : Runner Y := fun t =>
  let z := u t
  match z.2 with
  | none => (z.1,none)
  | some (x,t') =>
    let p := g x t'
    (z.1+p.1,p.2)

structure Models (u : Runner X) (c : Code X) (m : ℕ) : Prop where
  same : ∀ t, (u t).2 = pull t c
  bound : ∀ t, (u t).1 ≤ m

variable {u : Runner X} {c : Code X} {g : X → Runner Y} {f : X → Code Y}

theorem atom (x : X) (n : ℕ) : Models (done x) (.emit x) n :=
  ⟨fun t => by cases t <;> rfl,fun _ => Nat.zero_le _⟩

theorem look (c : Code X) : Models (sample c) c 0 := ⟨fun _ => rfl,fun _ => le_rfl⟩

theorem Models.pay (e : Models u c m) {k : ℕ} (a : k ≤ n) :
    Models (tick k u) c (n+m) :=
  ⟨e.same,fun t => Nat.add_le_add a (e.bound t)⟩

theorem Models.thenDo (e : Models u c m) (h : ∀ x, Models (g x) (f x) n) :
    Models (chain u g) (c.bind f) (m+n) := by
  constructor
  · intro t
    rw [pull_bind,← e.same]
    simp only [chain]
    cases (u t).2 with
    | none => rfl
    | some p => exact (h p.1).same p.2
  intro t
  simp only [chain]
  cases (u t).2 with
  | none => exact (e.bound t).trans (Nat.le_add_right ..)
  | some p => exact Nat.add_le_add (e.bound t) ((h p.1).bound p.2)

theorem observe (c : Code X) (h : ∀ x, Models (g x) (f x) n) :
    Models (chain (sample c) g) (c.bind f) n := by
  simpa only [zero_add] using (look c).thenDo h

end Directed.Online
