import Chords
namespace BH.Source
open Finset

def act (b : Bool) (x : ℝ) : ℝ := if b then x else 0

/-- Each chosen chord is the strict maximizer of a projection, so equal
endpoints force identical choices. The zero option is represented by false. -/
theorem unique_projection {m : ℕ} (x y : Fin m → ℝ) (a b : ℝ)
    (p q : Fin m → Bool)
    (best : ∀ i, ∀ t : Bool, t ≠ p i →
      act t (a*x i + b*y i) < act (p i) (a*x i + b*y i))
    (sameX : ∑ i, act (q i) (x i) = ∑ i, act (p i) (x i))
    (sameY : ∑ i, act (q i) (y i) = ∑ i, act (p i) (y i)) :
    q = p := by
  have proj (s : Fin m → Bool) :
      ∑ i, act (s i) (a*x i+b*y i) =
        a*(∑ i, act (s i) (x i)) + b*(∑ i, act (s i) (y i)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases s i <;> simp [act]
  by_contra h
  obtain ⟨i,hi⟩ : ∃ i, q i ≠ p i := by
    by_contra! h'
    exact h (funext h')
  have lower (j) (_ : j ∈ (univ : Finset (Fin m))) : act (q j) (a*x j+b*y j) ≤ act (p j) (a*x j+b*y j) := by
    by_cases e : q j = p j
    · rw [e]
    · exact (best j (q j) e).le
  have hh := sum_lt_sum lower ⟨i,mem_univ _,best i _ hi⟩
  rw [proj,proj,sameX,sameY] at hh
  exact lt_irrefl _ hh

/-- P5 and self-exposure imply the two inequalities below for each fixed j.
The label λ selects chord W(λ+1)−W(λ), with indices starting at zero. -/
theorem lemma9 {m : ℕ} (j : ℕ) (a b : ℝ) (x y : ℕ → ℝ) (index : Fin m → ℕ)
    (left : ∀ i, index i < j →
      a*x (index i)+b*y (index i) < a*x (index i+1)+b*y (index i+1))
    (right : ∀ i, j ≤ index i →
      a*x (index i+1)+b*y (index i+1) < a*x (index i)+b*y (index i))
    (q : Fin m → Bool)
    (sx : ∑ i, act (q i) (x (index i+1)-x (index i)) =
        ∑ i, act (decide (index i < j)) (x (index i+1)-x (index i)))
    (sy : ∑ i, act (q i) (y (index i+1)-y (index i)) =
        ∑ i, act (decide (index i < j)) (y (index i+1)-y (index i))) :
    q = fun i => decide (index i < j) := by
  refine unique_projection (fun i => x (index i+1)-x (index i)) (fun i => y (index i+1)-y (index i))
    a b _ _ ?_ sx sy
  intro i t ht
  by_cases hl : index i < j
  · have := left i hl
    cases t <;> simp [hl,act] at ht ⊢
    linarith
  · have := right i (by omega)
    cases t <;> simp [hl,act] at ht ⊢
    linarith

/-- L10. Exact count of fresh choices producing a split for j<k. -/
theorem lemma10 (j k q : ℕ) (hj : j < k) (hk : k < q) :
    let S := (range (q-1)).filter fun t => decide (t < j) ≠ decide (t < k)
    S.card = k-j ∧ (k-j:ℝ)/q ≤ (S.card:ℝ)/(q-1) := by
  dsimp only
  have eq : ((range (q-1)).filter fun t => decide (t < j) ≠ decide (t < k)) = Ico j k := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    by_cases a : i < j <;> by_cases b : i < k <;> simp [a,b] <;> omega
  rw [eq,Nat.card_Ico]
  refine ⟨rfl,?_⟩
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hkj : (j:ℝ) ≤ k := by exact_mod_cast hj.le
  rw [Nat.cast_sub hj.le]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

end BH.Source
#print axioms BH.Source.lemma9
#print axioms BH.Source.lemma10
