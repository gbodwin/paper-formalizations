import LocalError.RandomSize

namespace LocalError.Network
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem sampledAll (N : Network V) (r j : ℕ)
    (hn : 0 < Fintype.card V) (hr : 0 < r) (h : Fintype.card V ≤ r^5) :
    ∃ (Ω : Type) (D E : Finset Ω) (K : Ω → Finset (Sym2 V)),
      D.Nonempty ∧ E ⊆ D ∧ 128^j * E.card ≤ (Fintype.card V)^2 * D.card ∧
      (∀ f ∈ D, N.Valid (K f) ∧ (K f).card ≤ j*(339747843*(Fintype.card V*r^2))) ∧
      ∀ f ∈ D, f ∉ E → N.Spans univ (K f) 4 := by
  let n := Fintype.card V
  have ht : n ≤ r^2*(r^2*(n/r^4+1)) := by
    rw [← Nat.mul_assoc,show r^2*r^2 = r^4 by ring]
    exact (Nat.lt_mul_div_succ n (by positivity : 0 < r^4)).le
  have he : n ≤ r^3*(r^2*(0+1)) := by ring_nf; exact h
  have hk : r^3*r^3*(n/r^4) ≤ n*r^2 := by
    calc
      r^3*r^3*(n/r^4) = r^4*(n/r^4)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
  obtain ⟨_,_,_,_,_,T⟩ := N.trialFour univ (r^2) (r^3) 0 (n/r^4) hn ht he (by simp) hk
  obtain ⟨_,hd,hk,E,hs,hf,hg⟩ := T.repeatBound j
  rw [card_univ,Fintype.card_prod,← pow_two] at hf
  exact ⟨_,_,E,_,hd,hs,hf,hk,hg⟩

theorem sampled15 (N : Network V) :
    ∃ H, N.Spans univ H 4 ∧
      H.card^5 ≤ (1358991372 * ((Fintype.card V ^ 2).log2 + 1))^5 * (Fintype.card V)^7 := by
  let n := Fintype.card V
  by_cases hn : 0 < n
  · obtain ⟨r,hr,hp,hu⟩ := rounding n 5 (by decide) hn
    let j := (n^2).log2 + 1
    have h : n^2 < 128^j :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 128) j)
    obtain ⟨Ω,D,E,K,hD,_,hf,hk,hg⟩ := N.sampledAll r j hn hr hp
    have hno : ¬D ⊆ E := by
      intro sub
      have he := (Nat.mul_le_mul_left (128^j) (card_le_card sub)).trans hf
      exact (not_lt_of_ge he) (Nat.mul_lt_mul_of_pos_right h (card_pos.mpr hD))
    obtain ⟨f,hf,he⟩ := not_subset.mp hno
    refine ⟨K f,hg f hf he,(Nat.pow_le_pow_left (hk f hf).2 5).trans ?_⟩
    change (j*(339747843*(n*r^2)))^5 ≤ (1358991372*j)^5*n^7
    calc
      _ = (339747843*j*n)^5*(r^5)^2 := by ring
      _ ≤ (339747843*j*n)^5*(2^5*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
      _ = _ := by ring
  · have h : (univ : Finset (V × V)) = ∅ := by
      apply card_eq_zero.mp
      rw [card_univ,Fintype.card_prod,show Fintype.card V = 0 by omega,zero_mul]
    rw [h]
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
end LocalError.Network
