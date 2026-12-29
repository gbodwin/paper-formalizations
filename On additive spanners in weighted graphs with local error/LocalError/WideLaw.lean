import LocalError.WideCosts

namespace LocalError.Raised
open Finset Bernoulli Network
variable {V : Type} [Fintype V] [DecidableEq V] {t k : ℕ}

/-- Cross-multiplied conditional law for any event, including a hit
on each of two intersecting neighborhoods. Both denominators are positive. -/
theorem exact_law (ht : 0 < t) (hn : 0 < Fintype.card V)
    (X : Finset (V → Fin t)) (hx : X ⊆ space V t k) :
    let S := space V t k
    let P := wide_passed V t k
    let m := horizon (Fintype.card V) t k
    S.Nonempty ∧ P.Nonempty ∧
    (event S m X).card * S.card = X.card * P.card := by
  obtain ⟨x,hx'⟩ := space_live k ht hn
  refine ⟨⟨x,hx'⟩,wide_passed_live k ht hn,?_⟩
  dsimp only [wide_passed]
  rw [event_card hx' hx,event_card hx' Subset.rfl]
  ring

/-- Existence over all finite real-weight networks, including the empty host. -/
theorem corrected15 (N : Network V) :
    ∃ H, N.Spans univ H 4 ∧
      H.card^5 ≤ (3846400*((Fintype.card V ^ 2).log2+1))^5 * (Fintype.card V)^7 := by
  by_cases hn : 0 < Fintype.card V
  · let j := (Fintype.card V ^ 2).log2+1
    let vs := (univ : Finset V).toList
    obtain ⟨K,E,hf,hb,hg⟩ := real_all N vs (nodup_toList _) (by simp [vs]) hn j
    have h : (Fintype.card V)^2 < 128^j :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 128) j)
    have hd := Nat.pow_pos (n := 2) (DP.fifth_spec hn).1
    have hp := stacksExist V j hd hn
    have hne : ¬ univ ⊆ E := by
      intro sub
      have he := card_le_card sub
      rw [card_univ] at he
      exact (not_lt_of_ge ((Nat.mul_le_mul_left _ he).trans hf)) (Nat.mul_lt_mul_of_pos_right h hp)
    obtain ⟨f,_,ht⟩ := not_subset.mp hne
    exact ⟨_,hg f ht,(hb f).2⟩
  refine ⟨∅,⟨by simp [Valid],?_⟩,by simp⟩
  intro z
  exact (hn (Fintype.card_pos_iff.mpr ⟨z.1⟩)).elim

end LocalError.Raised
