import Spanning.Removal

/-! Physical names can differ from proof-state labels. Relabel just the
active endpoint block and keep the other name. This also handles the case
in which both blocks are active. -/
namespace Spanning.Sampling
open Spanning.State Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {s t : State V} {e : V × V} {b : ℕ} {G : Graph V}

structure Represents (s t : State V) : Prop where
  saved : s.saved = t.saved
  labels : ∀ x y, s.label x = s.label y ↔ t.label x = t.label y

omit [Fintype V] [DecidableEq V] in
theorem Represents.refl (s : State V) : Represents s s := ⟨rfl,fun _ _ => Iff.rfl⟩

omit [Fintype V] in
theorem Represents.query_eq (r : Represents s t) (e : V × V) :
    s.query e = t.query e := by simp [query,r.saved,r.labels]

theorem Represents.block_eq (r : Represents s t) (x : V) :
    s.block x = t.block x := by ext y; simp [r.labels]

theorem Represents.active_eq (r : Represents s t) (b : ℕ) (x : V) :
    s.active b x ↔ t.active b x := by simp [active,mass,r.block_eq]

theorem Represents.move (r : Represents s t) (he : e ∈ successes G s b) :
    e ∈ successes G t b := by
  obtain ⟨g,ne,le,lt⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨g,fun eq => ne ((r.labels _ _).mpr eq),by simpa only [smaller,mass,r.block_eq] using And.intro le lt⟩

def shifted (t : State V) (b : ℕ) (e : V × V) :=
  if t.active b e.1 then t.block e.1 else t.block e.2

def renameTo (t : State V) (b : ℕ) (e : V × V) :=
  if t.active b e.1 then t.label e.2 else t.label e.1

def physical (t : State V) (b : ℕ) (e : V × V) : State V :=
  ⟨insert e t.saved,fun x => if x ∈ shifted t b e then renameTo t b e else t.label x⟩

theorem transfer (he : e ∈ successes G t b) : shifted t b e ⊆ leaving t b e := by
  intro x hx
  apply (leaving_iff _).mpr
  have active := (mem_filter.mp (success_subset G t b he)).2
  unfold shifted at hx
  split at hx
  · rename_i yes
    have eq := mem_block.mp hx
    exact ⟨by unfold State.active; rw [mass_eq eq]; exact yes,.inl eq⟩
  · rename_i no
    have eq := mem_block.mp hx
    exact ⟨by unfold State.active; rw [mass_eq eq]; exact active.resolve_left no,.inr eq⟩

theorem Represents.physical_step (r : Represents s t) (b : ℕ) (e : V × V) :
    Represents (s.merge e) (physical t b e) := by
  refine ⟨by simp [physical,merge,r.saved],?_⟩
  intro x y
  by_cases a : t.active b e.1
  · simp only [physical,merge,shifted,renameTo,ite_eq_left a,mem_block]
    simp only [r.labels]
    split_ifs <;> rw [r.labels] <;> grind
  · simp only [physical,merge,shifted,renameTo,ite_eq_right a,mem_block,r.labels]
    split_ifs <;> exact r.labels _ _

theorem untouched (he : e ∈ successes G t b) (x : V) (out : x ∉ leaving t b e) :
    (physical t b e).label x = t.label x := by
  simp [physical,show x ∉ shifted t b e from fun h => out (transfer he h)]

omit [Fintype V] in
theorem merged_members (s : State V) (e : V × V) (x : V) :
    (s.merge e).label x = (s.merge e).label e.1 ↔
      s.label x = s.label e.1 ∨ s.label x = s.label e.2 := by
  simp only [merge]
  split_ifs <;> grind

theorem combined_row (t : State V) (b : ℕ) (e : V × V) :
    (physical t b e).block e.1 = t.block e.1 ∪ t.block e.2 := by
  rw [← ((Represents.refl t).physical_step b e).block_eq e.1]
  ext x
  simp [merged_members]

end Spanning.Sampling
