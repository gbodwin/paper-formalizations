import WeightedAdditive.LongGraph
open Finset
open scoped Classical
noncomputable section
namespace WA.LongExample
open N
variable {q b : ℕ}
local notation "I" => Fin (q+2)
local notation "U" => N q b
local notation "G" => graph q b
local notation "H" => base q b
local notation "s₀" => v (0 : Fin (q+2))
local notation "t₀" => v (Fin.last (q+1))
def cross (q b : ℕ) : Finset (N q b × N q b) :=
  (univ : Finset (Fin b × Fin b)).image fun p => (root false p.1,root true p.2)

theorem crossSize : #(cross q b) = b^2 := by
  unfold cross
  rw [card_image_of_injective]
  · simp [sq]
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  simpa using e

theorem adjacent (i j : Fin b) :
    s(root false i,root true j) ∈ H ∧ dist G (root false i) (root true j) ≤ 1 := by
  have e : s(root false i,root true j) ∈ H := mem_undirected.mpr (.inl (.cliqueE _ _ _ _ (by simp)))
  exact ⟨e,(Can.edge (sub e) (sub e)).lower⟩

theorem unique {x y : U} (ne : x ≠ y) {a : ℝ} (le : a ≤ 1) {F A : Ed U} {Z : Finset U} {i : ℕ}
    (p : Path G F x y a i A Z) : A = {s(x,y)} := by
  cases p with
  | nil => exact (ne rfl).elim
  | step _ q =>
    cases q with
    | nil => rfl
    | step _ w =>
      simp only [graph] at le
      linarith [w.nn]

theorem short {p : U × U} (h : p ∈ cross q b) {F A : Ed U} {Z : Finset U} {i : ℕ}
    (path : Path G F p.1 p.2 (dist G p.1 p.2) i A Z) : A ⊆ H := by
  obtain ⟨⟨j,k⟩,_,rfl⟩ := mem_image.mp h
  obtain ⟨e,le⟩ := adjacent (q := q) j k
  rw [unique (by simp) le path]
  exact singleton_subset_iff.mpr e

theorem demands (hq : 0 < q) (big : q^7 ≤ b^2) :
    ∃ P : Finset (U × U), #P = q^7 ∧ (s₀,t₀) ∈ P ∧
      ∀ p ∈ P, p ≠ (s₀,t₀) → p ∈ cross q b := by
  obtain ⟨T,inc,sz⟩ := exists_subset_card_eq
    ((Nat.sub_le (q^7) 1).trans (big.trans (crossSize (q := q)).ge))
  have ne : (s₀,t₀) ∉ T := by
    intro h
    obtain ⟨⟨i,j⟩,_,eq⟩ := mem_image.mp (inc h)
    simp at eq
  refine ⟨insert (s₀,t₀) T,?_,mem_insert_self ..,fun _ h neq => inc ((mem_insert.mp h).resolve_left neq)⟩
  rw [card_insert_of_notMem ne,sz,Nat.sub_add_cancel (Nat.pow_pos hq)]

/-- Every competing demand can buy its unique short path. The distinguished
geodesic still has strictly more omissions than q in the resulting graph. -/
theorem persists (hq : 0 < q) {P : Finset (U × U)} (other : ∀ p ∈ P, p ≠ (s₀,t₀) → p ∈ cross q b)
    {F : Ed U} (hf : F ⊆ H) (D : U × U → Ed U)
    (purchases : ∀ p ∈ P, D p = ∅ ∨
      ∃ i ≤ 1, ∃ Z, Path G F p.1 p.2 (dist G p.1 p.2) i (D p) Z)
    {i : ℕ} {A Z} (path : Path G (F ∪ P.biUnion D) s₀ t₀ (dist G s₀ t₀) i A Z) : q < i := by
  have inc : P.biUnion D ⊆ H := by
    apply biUnion_subset.mpr
    intro p hp
    rcases purchases p hp with h|⟨j,hj,T,t⟩
    · rw [h]; exact empty_subset _
    by_cases h : p = (s₀,t₀)
    · subst p
      have l := long hf t
      simp [label] at l
      omega
    exact short (other p hp h) t
  simpa [label] using long (union_subset hf inc) path


end WA.LongExample
