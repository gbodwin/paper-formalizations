import Amplification.Sparse
import Amplification.Dense

open SimpleGraph Finset
namespace Amplification
open scoped Classical
variable {V : Type} [Fintype V]

/-- Theorem 1.1 in finite, uniform form for every positive k, parametrized by
the actual minimum number of edges in an exact preserver. -/
theorem amplification (G : SimpleGraph V) (P : Finset (V × V)) {k : ℕ} (hk : 0 < k) :
    ∃ M, Spans G M P 0 ∧
      (∀ L, Spans G L P 0 → M.edgeFinset.card ≤ L.edgeFinset.card) ∧
      Output (Fintype.card V) P.card (terminals P).card M.edgeFinset.card k := by
  obtain ⟨M,hM,he,hmin⟩ := minimal G P
  refine ⟨M,hM,hmin,?_⟩
  by_cases h : M.edgeFinset.card ≤ (terminals P).card
  · exact Matching.sparse (terminal_bounds P).1 (terminal_bounds P).2 (card_le_univ _) h hk
  have ht : 0 < (terminals P).card := by
    by_contra! hz
    have hp : P.card = 0 := by have := (terminal_bounds P).2; simp [Nat.eq_zero_of_le_zero hz] at this; exact card_eq_zero.mpr this
    have bot : Spans G ⊥ P 0 := by rw [card_eq_zero.mp hp]; simp [Spans]
    have hm := hmin _ bot
    have hb : (⊥ : SimpleGraph V).edgeFinset.card = 0 := by simp
    have hup := hm.trans_eq (by convert hb using 1; congr 1; ext; simp)
    omega
  exact dense he ht (by omega) hk

/-- The lower bound of the output graph itself is obtained by taking H = G. -/
theorem Conclusion.lower {n p t m k : ℕ} {G : SimpleGraph V} {P : Finset (V × V)}
    (h : Conclusion n p t m k G P) :
    m*t^(k-1) ≤ 2*32^k*G.edgeFinset.card :=
  h.hard G ⟨le_rfl,fun _ _ => le_self_add⟩

end Amplification
