import Directed.Weighted
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max

/-! Exponential reference solver on a resource system. No running time assertion. -/
namespace Directed
open Finset
variable {V K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Hits (R : Finset (Finset V)) (X : Finset V) := ∀ S ∈ R, ∃ x ∈ S, x ∈ X

instance [DecidableEq V] (R : Finset (Finset V)) (X : Finset V) : Decidable (Hits R X) := by
  unfold Hits
  infer_instance

def Covers (R : Finset (Finset V)) (w : V → K) :=
  ∀ S ∈ R, 1 ≤ ∑ x ∈ S, w x

instance (R : Finset (Finset V)) (w : V → K) : Decidable (Covers R w) := by
  unfold Covers
  infer_instance

section
variable [Fintype V] [DecidableEq V] {R : Finset (Finset V)} {X : Finset V} {c w : V → K}

def feasible (R : Finset (Finset V)) := univ.filter (Hits R)

theorem mem_feasible : X ∈ feasible R ↔ Hits R X := by simp [feasible]

theorem feasible_iff : (feasible R).Nonempty ↔ ∅ ∉ R := by
  constructor
  · rintro ⟨X, hx⟩ e
    obtain ⟨x,hx',_⟩ := mem_feasible.mp hx _ e
    exact notMem_empty x hx'
  · intro h
    refine ⟨univ, mem_feasible.mpr ?_⟩
    intro S hs
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (show S ≠ ∅ by rintro rfl; exact h hs)
    exact ⟨x, hx, mem_univ x⟩

def winners (R : Finset (Finset V)) (c : V → K) : Finset (Finset V) :=
  (feasible R).filter (fun X => ∀ Y ∈ feasible R, ∑ x ∈ X, c x ≤ ∑ x ∈ Y, c x)

omit [IsStrictOrderedRing K] in
theorem mem_winners : X ∈ winners R c ↔
    Hits R X ∧ ∀ Y, Hits R Y → ∑ x ∈ X, c x ≤ ∑ x ∈ Y, c x := by
  simp only [winners, mem_filter, mem_feasible]

omit [IsStrictOrderedRing K] in
theorem winners_iff : (winners R c).Nonempty ↔ ∅ ∉ R := by
  rw [← feasible_iff]
  constructor
  · rintro ⟨X, hx⟩
    exact ⟨X, (mem_filter.mp hx).1⟩
  · intro h
    obtain ⟨X, hx, hmin⟩ := exists_min_image (feasible R) (fun X => ∑ x ∈ X, c x) h
    exact ⟨X, mem_filter.mpr ⟨hx, hmin⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem Covers.no_empty (hw : Covers R w) : ∅ ∉ R := by
  intro h
  exact one_pos.not_ge (by simpa only [sum_empty] using hw _ h)
end

section Vertex
variable [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {D : Finset (V × V)} {w c : V → K} {X S : Finset V}

instance decideCan (G : V → V → Prop) [DecidableRel G] (S : Finset V) (a b : V) :
    Decidable (Can G S a b) :=
  decidable_of_iff (check G (S.sort (· ≤ ·)) a b = true) (by rw [check_iff, sort_toFinset])

instance decideFar (G : V → V → Prop) [DecidableRel G] (w : V → K) (a b : V) :
    Decidable (Far G w a b) := by
  unfold Far
  infer_instance

def rows (G : V → V → Prop) [DecidableRel G] (D : Finset (V × V)) : Finset (Finset V) :=
  univ.filter (fun S => ∃ p ∈ D, Can G S p.1 p.2)

theorem mem_rows : S ∈ rows G D ↔ ∃ p ∈ D, Can G S p.1 p.2 := by simp [rows]

def farPairs (G : V → V → Prop) [DecidableRel G] (w : V → K) : Finset (V × V) :=
  univ.filter (fun p => Far G w p.1 p.2)

omit [IsStrictOrderedRing K] in
theorem covers_iff : Covers (rows G D) w ↔ ∀ p ∈ D, Far G w p.1 p.2 := by
  constructor
  · exact fun h p hp S hs => h S (mem_rows.mpr ⟨p, hp, hs⟩)
  · intro h S hs
    obtain ⟨p,hp,hcan⟩ := mem_rows.mp hs
    exact h p hp S hcan

omit [IsStrictOrderedRing K] in
theorem far_covers (G : V → V → Prop) [DecidableRel G] (w : V → K) :
    Covers (rows G (farPairs G w)) w :=
  covers_iff.mpr fun _ hp => (mem_filter.mp hp).2

omit [IsStrictOrderedRing K] in
theorem hits_far_iff : Hits (rows G (farPairs G w)) X ↔ Cuts G w X := by
  constructor
  · intro h a b hab S hs
    exact h S (mem_rows.mpr ⟨(a,b), mem_filter.mpr ⟨mem_univ _, hab⟩, hs⟩)
  · intro h S hs
    obtain ⟨p,hp,hcan⟩ := mem_rows.mp hs
    exact h p.1 p.2 (mem_filter.mp hp).2 S hcan

def solve (G : V → V → Prop) [DecidableRel G] (c w : V → K) :=
  winners (rows G (farPairs G w)) c

theorem solve_total (G : V → V → Prop) [DecidableRel G] (c w : V → K) :
    (solve G c w).Nonempty := winners_iff.mpr (far_covers G w).no_empty

omit [IsStrictOrderedRing K] in
theorem solve_spec : X ∈ solve G c w ↔ Cuts G w X ∧
    ∀ Y, Cuts G w Y → ∑ x ∈ X, c x ≤ ∑ x ∈ Y, c x := by
  simp only [solve, mem_winners, hits_far_iff]

end Vertex
end Directed
