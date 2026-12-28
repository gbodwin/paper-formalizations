import SpannerBudget
namespace IndependentDraws
open RestorableShortestPaths Distributed Local Truncated Additive
variable {n m c σ r : Nat} {α : Type} [Fintype α]

/-- Per-coordinate bijection. Applied separately to each edge, vertex or delay index. -/
noncomputable def word (b : Nat) : (Fin b → Bool) ≃ Fin (2^b) :=
  Fintype.equivOfCardEq (by simp)

def Dyadic (α : Type) [Fintype α] := ∃ b : Nat, Fintype.card α = 2^b

theorem table (m b : Nat) : Dyadic (Fin m → Fin (2^b)) := by
  refine ⟨b*m,?_⟩
  simp [pow_mul]

theorem join {β : Type} [Fintype β] (a : Dyadic α) (b : Dyadic β) : Dyadic (α × β) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨i+j,by rw [Fintype.card_prod,hi,hj,pow_add]⟩

theorem total₂ (n m c σ : Nat) : Dyadic (Tape₂ n m c σ) :=
  join (table _ _) (join (table _ _) (table _ _))
theorem total₃ (n m c σ : Nat) : Dyadic (Tape₃ n m c σ) :=
  join (table _ _) (join (table _ _) (join (table _ _) (table _ _)))
theorem public₂ (n m c : Nat) : Dyadic (Coin n 2 × Random₂ n m c) :=
  join (table _ _) (total₂ _ _ _ _)
theorem public₃ (n m c : Nat) : Dyadic (Coin n 8 × Random₃ n m c) :=
  join (table _ _) (total₃ _ _ _ _)

theorem realized {E : α → Prop} (hn : 2 ≤ n) (hc : 0 < c)
    (dy : Dyadic α) (hi : Usually n c E) : ∃ z, E z := by
  classical
  obtain ⟨b,hb⟩ := dy
  have ha : 0 < Fintype.card α := hb.symm ▸ Nat.pow_pos (by decide)
  have h : 1 < n^c := by
    exact lt_of_lt_of_le (by omega : 1<n) (Nat.le_self_pow hc.ne' _)
  by_contra! bad
  have bound : Fintype.card α * n^c ≤ Fintype.card α := by
    simpa only [Usually,bad,not_false_eq_true,Finset.filter_true,Finset.card_univ] using hi
  have large := Nat.mul_lt_mul_of_pos_left h ha
  rw [mul_one] at large
  exact large.not_ge bound

#print axioms word
#print axioms total₂
#print axioms total₃
#print axioms public₂
#print axioms public₃
#print axioms realized
end IndependentDraws
