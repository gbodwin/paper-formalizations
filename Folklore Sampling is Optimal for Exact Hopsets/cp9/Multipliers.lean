import Results
import Corollary
namespace BH
open Sample

/-- A single witness for every multiplier C through t. Taking t = n.log2+1
includes every fixed multiplier eventually, with the printed soft loss. -/
theorem uniform7 (n p t : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V), Fintype.card V = n ∧ Undirected G ∧
      ∀ C ≤ t, ∀ H D, Finset.card H ≤ C*p → Exact G H D →
        n^2 ≤ 10240*p*t*D^2 := by
  obtain ⟨V,i,G,size,und,hard⟩ := theorem7 n (t*p) hn (Nat.mul_pos ht hp)
  refine ⟨V,i,G,size,und,?_⟩
  intro C hc H D budget sol
  linarith only [hard H D (budget.trans (Nat.mul_le_mul_right p hc)) sol]

theorem uniform8 (n p t : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (h : V → ℕ),
      Fintype.card V = n ∧ Layered E h ∧
      ∀ C ≤ t, ∀ H D, Finset.card H ≤ C*p → Shortcut E H D →
        n^4 ≤ A*p^3*t^3*D^4 ∧ ∀ a : ℕ, n ≤ a*t*p → n^5 ≤ A*a*p^4*t^4*D^4 := by
  obtain ⟨V,i,E,h,size,lay,hard⟩ := theorem8 n (t*p) hn (Nat.mul_pos ht hp)
  refine ⟨V,i,E,h,size,lay,?_⟩
  intro C hc H D budget sol
  obtain ⟨first,second⟩ := hard H D (budget.trans (Nat.mul_le_mul_right p hc)) sol
  constructor
  · linarith only [first]
  intro a ha
  rw [Nat.mul_assoc] at ha
  linarith only [second a ha]

theorem uniformC1 (n t : ℕ) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Fintype.card V = n ∧ Undirected G ∧ (∀ u v w, G u v w → w=1) ∧
      ∀ C ≤ t, ∀ H D, Finset.card H ≤ C*n → Exact G H D → n ≤ A*(2*t)^3*D^4 := by
  obtain ⟨V,i,G,size,und,one,hard⟩ := corollary1 n t hn ht
  exact ⟨V,i,G,size,und,one,fun _ hc H D budget sol =>
    hard H D (budget.trans (Nat.mul_le_mul_right n hc)) sol⟩

theorem eventual_factor (C n : ℕ) (big : 2^C ≤ n) : C ≤ n.log2+1 := by
  have hn : 0 < n := (Nat.two_pow_pos C).trans_le big
  by_contra! h
  exact (not_lt_of_ge big) ((Nat.log2_lt hn.ne').mp (by omega : n.log2 < C))
end BH
#check BH.uniform7
#check BH.uniform8
#check BH.uniformC1
#print axioms BH.uniform7
#print axioms BH.uniform8
#print axioms BH.uniformC1
#print axioms BH.eventual_factor
