import LocalError.PlusFour

namespace LocalError.Network
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem amplifyFour (N : Network V) (P : Finset (V × V)) (r j : ℕ)
    (hn : 0 < Fintype.card V) (hr : 0 < r) (h : Fintype.card V ≤ r^5)
    (hp : P.card < 2^j) :
    ∃ H, N.Spans P H 4 ∧ H.card ≤ j * (21235971 * (Fintype.card V*r^2)) := by
  induction j generalizing P with
  | zero =>
    have hz : P = ∅ := card_eq_zero.mp (by simpa using hp)
    subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  | succ j ih =>
    obtain ⟨H,Q,hH,hc,_,hq,hg⟩ := N.roundFour P r 0 hn hr (by simpa using h) (by simp)
    rw [pow_succ] at hp
    obtain ⟨K,hK,hk⟩ := ih Q (by omega)
    refine ⟨H ∪ K,join hH hK hg,?_⟩
    rw [Nat.succ_mul,Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add hc hk)

/-- Theorem 1.5. Deterministic amplification with exact finite rounding. -/
theorem theorem15 (N : Network V) :
    ∃ H, N.Spans univ H 4 ∧
      H.card^5 ≤ (84943884 * ((Fintype.card V ^ 2).log2 + 1))^5 * (Fintype.card V)^7 := by
  let n := Fintype.card V
  by_cases hn : 0 < n
  · obtain ⟨r,hr,hp,hu⟩ := rounding n 5 (by decide) hn
    let j := (n^2).log2 + 1
    have h : (univ : Finset (V × V)).card < 2^j := by
      rw [card_univ,Fintype.card_prod,← pow_two]
      exact Nat.lt_log2_self
    obtain ⟨H,hH,hc⟩ := N.amplifyFour univ r j hn hr hp h
    refine ⟨H,hH,(Nat.pow_le_pow_left hc 5).trans ?_⟩
    change (j*(21235971*(n*r^2)))^5 ≤ (84943884*j)^5*n^7
    calc
      _ = (21235971*j*n)^5*(r^5)^2 := by ring
      _ ≤ (21235971*j*n)^5*(2^5*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
      _ = _ := by ring
  · have h : (univ : Finset (V × V)) = ∅ := by
      apply card_eq_zero.mp
      rw [card_univ,Fintype.card_prod,show Fintype.card V = 0 by omega,zero_mul]
    rw [h]
    exact ⟨∅,by simp [Spans,Valid],by simp⟩

end LocalError.Network
