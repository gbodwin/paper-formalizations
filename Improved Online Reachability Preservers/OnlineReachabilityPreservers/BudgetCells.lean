import OnlineReachabilityPreservers.BudgetSeed

/-! Put the rays into disjoint diagonals in the square of budget exponents.
The shared diagonal belongs only to the vertex-heavy side. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetGrid
open Finset
open scoped Classical
variable {k : ℕ}

noncomputable def cells (half : Bool) (k m : ℕ) :=
  (range (m+1) ×ˢ range (m+1)).filter fun e => Box half k (2^e.1) (2^e.2)

def stripe (s : Finset (ℕ × ℕ)) (left : Bool) (d : ℕ) :=
  s.filter fun e => if left then e.1 = e.2+d else e.2 = e.1+(d+1)

theorem pack (s : Finset (ℕ × ℕ)) (r : ℕ) :
    (∑ d ∈ range (r+1), (stripe s true d).card) +
    (∑ d ∈ range r, (stripe s false d).card) ≤ s.card := by
  have separate (left : Bool) (t : ℕ) :
      (↑(range t) : Set ℕ).PairwiseDisjoint (stripe s left) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e h g
    cases left <;> simp [stripe] at h g <;> omega
  have split : Disjoint ((range (r+1)).biUnion (stripe s true))
      ((range r).biUnion (stripe s false)) := by
    apply disjoint_left.mpr
    intro e h g
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp g
    simp [stripe] at hi hj
    omega
  rw [← card_biUnion (separate true (r+1)),← card_biUnion (separate false r),
    ← card_union_of_disjoint split]
  apply card_le_card
  intro e h
  rcases mem_union.mp h with h|h <;>
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h <;> exact (mem_filter.mp hi).1

theorem diagonal (half : Bool) (two : 2 ≤ k) (m d : ℕ) (left : Bool) :
    15*m-656 ≤ 47*(if left then d else d+1) +
      95*(stripe (cells half k m) left d).card := by
  cases left
  · by_cases hd : d+1 ≤ m
    · have sub : (ray half k 0 (d+1) (m-(d+1))).card ≤
          (stripe (cells half k m) false d).card := by
        apply card_le_card_of_injOn (fun j => (j,d+1+j))
        · intro j hj
          simp [ray] at hj
          simp [stripe,cells,hj.2]
          omega
        intro i _ j _ eq
        exact congrArg Prod.fst eq
      have := frequency half two (Or.inl rfl : 0 = 0 ∨ d+1 = 0) (m-(d+1))
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    simp
    omega
  by_cases hd : d ≤ m
  · have sub : (ray half k d 0 (m-d)).card ≤
        (stripe (cells half k m) true d).card := by
      apply card_le_card_of_injOn (fun j => (d+j,j))
      · intro j hj
        simp [ray] at hj
        simp [stripe,cells,hj.2]
        omega
      intro i _ j _ eq
      exact congrArg Prod.snd eq
    have := frequency half two (Or.inr rfl : d = 0 ∨ 0 = 0) (m-d)
    simp only [↓reduceIte]
    omega
  simp
  omega

end OnlineReachabilityPreservers.BudgetGrid
