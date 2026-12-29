import PathDiscrepancy.Routes
import PathDiscrepancy.Alternation

/-! Section 4. A finite, uniform, fourth-power statement of Theorem 1.6.
The only external input is the d=2, growth constant 2 case of Proposition 3.6. -/
namespace PathDiscrepancy
open Finset
universe u

variable {X : Type u} [DecidableEq X]

/-- A row is the set of columns with entry 1. For any restriction Y the remaining
entries are precisely the membership indicators of Y ∩ row. -/
def incidence (row : Finset X) (x : X) : ℤ := if x ∈ row then 1 else 0

def linearAnswer (U row : Finset X) (c : X → Bool) : ℤ :=
  ∑ x ∈ U, incidence row x * sign (c x)

theorem linearAnswer_eq (U row : Finset X) (c : X → Bool) :
    linearAnswer U row c = ∑ x ∈ U ∩ row, sign (c x) := by
  rw [linearAnswer, ← filter_mem_eq_inter, sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ row <;> simp [incidence, h]

/-- Definition 1.3 as a bound on the fourth power of hereditary discrepancy.
The coloring is chosen separately for every Y. Its values outside Y are immaterial. -/
def herdiscFourthLE (U : Finset X) (rows : Finset (List X)) (B : ℕ) : Prop :=
  ∀ Y ⊆ U, ∃ c : X → Bool, ∀ p ∈ rows,
    |linearAnswer Y p.toFinset c| ^ 4 ≤ (B : ℤ)

/-- Explicit external premise [50], Theorem 1.2, specialized to d=2 and c=2.
K bounds the fourth power of the absolute constant. Repeated rows are immaterial
for the maximum norm. This premise contains no paths or hereditary conclusion. -/
def MatousekTwo (K : ℕ) : Prop :=
  ∀ {T : Type u} [DecidableEq T] (Y : Finset T) (F : Finset (Finset T)),
    (∀ S ∈ F, S ⊆ Y) →
    (∀ A ⊆ Y, A.Nonempty → (F.image (fun S => A ∩ S)).card ≤ 2 * A.card^2) →
    ∃ c : T → Bool, ∀ S ∈ F, |∑ x ∈ S, sign (c x)| ^ 4 ≤ ((K * Y.card : ℕ) : ℤ)

theorem consistent_upper {K : ℕ} (external : MatousekTwo.{u} K)
    {rows : Finset (List X)} {seg : X → X → List X}
    (hc : consistent rows seg) (U : Finset X) :
    herdiscFourthLE U rows (K * U.card) := by
  intro Y hY
  have sub : ∀ S ∈ rows.image (traceSet Y), S ⊆ Y := by
    intro S hS
    obtain ⟨p, _, rfl⟩ := mem_image.mp hS
    exact inter_subset_left
  have growth : ∀ A ⊆ Y, A.Nonempty →
      ((rows.image (traceSet Y)).image (fun S => A ∩ S)).card ≤ 2 * A.card^2 := by
    intro A hA hn
    rw [image_image]
    apply (restrictedShatter hc A Y hA).trans
    have pos := Nat.mul_pos (card_pos.mpr hn) (card_pos.mpr hn)
    rw [sq]
    omega
  obtain ⟨c, bound⟩ := external Y _ sub growth
  refine ⟨c, fun p hp => ?_⟩
  rw [linearAnswer_eq]
  exact (bound _ (mem_image_of_mem (traceSet Y) hp)).trans
    (Int.ofNat_le.mpr (Nat.mul_le_mul_left K (card_le_card hY)))

/-- Theorem 1.6, conditional only on the separately named external shatter theorem.
V has n vertices and E has m arcs. Any ordered additive real-weight model is allowed. -/
theorem directed_one_six {V : Type u} [Fintype V] [DecidableEq V]
    {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {K : ℕ} (external : MatousekTwo.{u} K)
    (E : Finset (Directed.Arc V)) (w : Directed.Arc V → R)
    (π : V → V → List (Directed.Arc V))
    (all : ∀ x y, Directed.UniqueShortest E w x (π x y) y) :
    herdiscFourthLE univ (Directed.vertexRows π) (K * Fintype.card V) ∧
    herdiscFourthLE E (Directed.edgeRows π) (K * E.card) := by
  rw [← Finset.card_univ]
  exact ⟨consistent_upper external (Directed.vertex_consistent all) univ,
    consistent_upper external (Directed.edge_consistent all) E⟩

end PathDiscrepancy
