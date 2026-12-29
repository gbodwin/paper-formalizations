import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! An arc stores a witness for its unoriented projection. Opposite witnesses may coexist.
Bounding the number of witnesses also bounds the number of projected edges. -/
namespace DynamicSpanners
variable {V : Type*}

abbrev Graph (V : Type*) := Finset (V × V)

def Adj (G : Graph V) (u v : V) := (u,v) ∈ G ∨ (v,u) ∈ G

def Sub (G H : Graph V) := ∀ ⦃u v⦄, Adj G u v → Adj H u v

theorem Adj.rev {G : Graph V} {u v : V} (e : Adj G u v) : Adj G v u := e.symm

theorem Sub.of_subset {G H : Graph V} (s : G ⊆ H) : Sub G H :=
  fun _ _ e => e.imp (@s _) (@s _)

theorem Sub.trans {G H J : Graph V} (s : Sub G H) (t : Sub H J) : Sub G J :=
  fun _ _ e => t (s e)

inductive Walk (G : Graph V) : V → V → ℕ → Prop
| nil (u) : Walk G u u 0
| step {u v w k} : Adj G u v → Walk G v w k → Walk G u w (k+1)

variable {G H J : Graph V} {u v w : V} {k l : ℕ}

theorem Walk.join (a : Walk G u v k) (b : Walk G v w l) : Walk G u w (k+l) := by
  induction a with
  | nil => simpa using b
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih b)

def Within (G : Graph V) (k : ℕ) (u v : V) := ∃ i ≤ k, Walk G u v i

theorem Within.rev (a : Within G k u v) : Within G k v u := by
  obtain ⟨i, hi, h⟩ := a
  refine ⟨i, hi, ?_⟩
  clear hi
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact ih.join (.step e.rev (.nil _))

theorem Within.mono (h : Within G k u v) (s : Sub G H) : Within H k u v := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi, ?_⟩
  clear hi
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (s e) ih

def Covers (k : ℕ) (G H : Graph V) := ∀ ⦃u v⦄, Adj G u v → Within H k u v

theorem Covers.walk (h : Covers k G H) (p : Walk G u v l) : Within H (k*l) u v := by
  induction p with
  | nil => exact ⟨0, Nat.zero_le _, .nil _⟩
  | step e _ ih =>
    obtain ⟨i, hi, a⟩ := h e
    obtain ⟨j, hj, b⟩ := ih
    refine ⟨i+j, ?_, a.join b⟩
    rw [Nat.mul_succ, Nat.add_comm i]; exact Nat.add_le_add hj hi

/-- Least finite walk length, with none denoting infinity. -/
noncomputable def dist (G : Graph V) (u v : V) : Option ℕ := by
  classical
  exact if h : ∃ i, Walk G u v i then some (Nat.find h) else none

def Spanner (k : ℕ) (G H : Graph V) :=
  Sub H G ∧ ∀ u v i, dist G u v = some i → ∃ j ≤ k*i, dist H u v = some j

theorem adjacency (s : Sub H G) (e : Covers k G H) : Spanner k G H := by
  classical
  refine ⟨s, fun x y i hi => ?_⟩
  unfold dist at hi ⊢
  split at hi
  next h =>
    cases Option.some.inj hi
    obtain ⟨j, hj, p⟩ := e.walk (Nat.find_spec h)
    have h' : ∃ j, Walk H x y j := ⟨j, p⟩
    rw [dite_eq_left h']
    exact ⟨_, (Nat.find_min' h' p).trans hj, rfl⟩
  next => contradiction

variable [DecidableEq V]

theorem sub_union (a : Sub H G) (b : Sub J G) : Sub (H ∪ J) G := by
  intro x y e
  rcases e with e | e <;> rcases Finset.mem_union.mp e with h | h
  · exact a (.inl h)
  · exact b (.inl h)
  · exact a (.inr h)
  · exact b (.inr h)

theorem splice (a : ∀ ⦃u v⦄, Adj G u v → Adj J u v ∨ Within H k u v)
    {K : Graph V} (b : Covers k J K) : Covers k G (H ∪ K) := by
  intro x y e
  rcases a e with h | h
  · exact (b h).mono (.of_subset Finset.subset_union_right)
  · exact h.mono (.of_subset Finset.subset_union_left)

theorem decompose {K : Graph V} (a : Covers k G H) (b : Covers k J (K : Graph V)) :
    Covers k (G ∪ J) (H ∪ K) := by
  apply splice (J := J) _ b
  intro x y e
  rcases e with e | e <;> rcases Finset.mem_union.mp e with h | h
  · exact .inr (a (.inl h))
  · exact .inl (.inl h)
  · exact .inr (a (.inr h))
  · exact .inl (.inr h)

end DynamicSpanners
