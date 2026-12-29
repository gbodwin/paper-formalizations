import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union

/-! Printed pp. 1–4. Edges are stored once, smaller endpoint first on Fin n.
The graph lemmas hold more generally for arbitrary sets of pairs. -/
namespace Spanning
abbrev Graph (V : Type) := Finset (V × V)

def Simple {n : ℕ} (G : Graph (Fin n)) : Prop := ∀ e ∈ G, e.1 < e.2

variable {V : Type} {G H J : Graph V} {x y z : V}

/-- Length-indexed undirected walks, including isolated vertices. -/
inductive Walk (G : Graph V) : V → V → ℕ → Prop
| nil (x : V) : Walk G x x 0
| edge {u v} : (u,v) ∈ G → Walk G u v 1
| rev {u v l} : Walk G u v l → Walk G v u l
| join {u v w i j} : Walk G u v i → Walk G v w j → Walk G u w (i+j)

def Reach (G : Graph V) (x y : V) : Prop := ∃ l, Walk G x y l

theorem Reach.refl (G : Graph V) (x : V) : Reach G x x := ⟨0, .nil x⟩
theorem Reach.edge (h : (x,y) ∈ G) : Reach G x y := ⟨1, .edge h⟩
theorem Reach.symm (h : Reach G x y) : Reach G y x := by
  obtain ⟨l,w⟩ := h
  exact ⟨l, .rev w⟩
theorem Reach.trans (h : Reach G x y) (g : Reach G y z) : Reach G x z := by
  obtain ⟨l,w⟩ := h
  obtain ⟨m,v⟩ := g
  exact ⟨l+m, .join w v⟩

theorem Reach.lift (h : Reach G x y) (f : ∀ e ∈ G, Reach H e.1 e.2) : Reach H x y := by
  obtain ⟨l,w⟩ := h
  induction w with
  | nil u => exact .refl _ _
  | edge a => exact f _ a
  | rev _ ih => exact ih.symm
  | join _ _ i j => exact i.trans j

theorem Reach.mono (h : Reach G x y) (s : G ⊆ H) : Reach H x y :=
  h.lift fun _ e => .edge (s e)

def Spans (G H : Graph V) : Prop :=
  H ⊆ G ∧ ∀ x y, Reach G x y ↔ Reach H x y

theorem spans_of_edges (s : H ⊆ G) (f : ∀ e ∈ G, Reach H e.1 e.2) : Spans G H :=
  ⟨s, fun _ _ => ⟨fun h => h.lift f, fun h => h.mono s⟩⟩

/-- Definition 1.2 for positive k. -/
def Certificate [DecidableEq V] (G H : Graph V) (k : ℕ) : Prop :=
  H ⊆ G ∧ ∀ F ⊆ G, F.card < k → Spans (G \ F) (H \ F)

theorem certificate_one [DecidableEq V] : Certificate G H 1 ↔ Spans G H := by
  constructor
  · intro h
    simpa using h.2 ∅ (Finset.empty_subset _) (by simp)
  · intro h
    refine ⟨h.1, fun F _ a => ?_⟩
    have he : F = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [he] using h

/-- Definition 1.3 phrased without an infinity convention, using all walk lengths. -/
def Spanner (G H : Graph V) (k : ℕ) : Prop :=
  H ⊆ G ∧ ∀ x y l, Walk G x y l → ∃ m ≤ k*l, Walk H x y m

theorem spanner_of_edges {k : ℕ} (s : H ⊆ G)
    (f : ∀ e ∈ G, ∃ m ≤ k, Walk H e.1 e.2 m) : Spanner G H k := by
  refine ⟨s, fun x y l w => ?_⟩
  induction w with
  | nil u => exact ⟨0, Nat.zero_le _, .nil _⟩
  | edge a => simpa using f _ a
  | rev _ ih =>
    obtain ⟨m,le,v⟩ := ih
    exact ⟨m,le,.rev v⟩
  | join _ _ i j =>
    obtain ⟨m,hm,v⟩ := i
    obtain ⟨n,hn,u⟩ := j
    exact ⟨m+n, by rw [Nat.mul_add]; exact Nat.add_le_add hm hn, .join v u⟩

end Spanning
