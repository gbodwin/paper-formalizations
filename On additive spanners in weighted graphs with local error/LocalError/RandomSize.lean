import LocalError.RandomRound
import LocalError.PlusFour

namespace LocalError.Network
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem halfCube (r p : ℕ) (hr : 0 < r) (h : 128*p ≤ r^3) :
    ∃ t : ℕ, t < r ∧ p ≤ t^3 ∧ 2*t ≤ r := by
  by_cases h1 : r = 1
  · subst r
    exact ⟨0,by decide,by norm_num at h ⊢; omega,by decide⟩
  let t := (r+3)/4
  have h2 : r ≤ 4*t := by unfold t; omega
  refine ⟨t,by unfold t; omega,?_,by unfold t; omega⟩
  have h4 := h.trans (Nat.pow_le_pow_left h2 3)
  rw [mul_pow] at h4
  norm_num at h4
  omega

theorem sampledTwo (N : Network V) (P : Finset (V × V)) (r : ℕ) (h : P.card ≤ r^3) :
    ∃ H, N.Spans P H 2 ∧ H.card ≤ 18436 * (Fintype.card V*r) := by
  induction r using Nat.strong_induction_on generalizing P with
  | h r ih =>
    by_cases hz : P = ∅
    · subst P
      exact ⟨∅,by simp [Spans,Valid],by simp⟩
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    have hr : 0 < r := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at h
      simp at h
      contradiction
    obtain ⟨z,_⟩ := nonempty_iff_ne_empty.mpr hz
    have hn := Fintype.card_pos_iff.mpr (Nonempty.intro z.1)
    let n := Fintype.card V
    have he := (Nat.lt_mul_div_succ n (by positivity : 0 < r^2)).le
    have hm : P.card*(n/r^2) ≤ n*r := by
      calc
        _ ≤ r^3*(n/r^2) := Nat.mul_le_mul_right _ h
        _ = r^2*(n/r^2)*r := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
    obtain ⟨_,_,_,ht⟩ := N.trialTwo P r _ hn (by rw [← mul_assoc,← pow_two]; exact he) hm
    obtain ⟨H,Q,hH,hc,_,hq,hg⟩ := ht.slack
    obtain ⟨t,ht,hp',hs⟩ := halfCube r Q.card hr (hq.trans h)
    obtain ⟨K,hK,hk⟩ := ih t ht Q hp'
    refine ⟨H ∪ K,join hH hK hg,?_⟩
    have hh := Nat.mul_le_mul_left (Fintype.card V) hs
    rw [Nat.mul_left_comm] at hh
    have hh' := card_union_le H K
    omega

theorem sampled13 (N : Network V) (P : Finset (V × V)) :
    ∃ H, N.Spans P H 2 ∧ H.card^3 ≤ 36872^3 * (Fintype.card V)^3 * P.card := by
  by_cases hz : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  obtain ⟨r,_,hp,hr⟩ := rounding P.card 3 (by decide) (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  obtain ⟨H,hH,hc⟩ := N.sampledTwo P r hp
  refine ⟨H,hH,(Nat.pow_le_pow_left hc 3).trans ?_⟩
  calc
    _ = (18436 * Fintype.card V)^3 * r^3 := by ring
    _ ≤ (18436 * Fintype.card V)^3 * (2^3 * P.card) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

private theorem halfSeventh (r p : ℕ) (hr : 0 < r) (h : 128*p ≤ r^7) :
    ∃ t : ℕ, t < r ∧ p ≤ t^7 ∧ 2*t^2 ≤ r^2 := by
  by_cases h1 : r = 1
  · subst r
    exact ⟨0,by decide,by norm_num at h ⊢; omega,by decide⟩
  let t := (r+1)/2
  have h2 : r ≤ 2*t := by unfold t; omega
  have h3 : 2*t ≤ r+1 := by unfold t; omega
  refine ⟨t,by omega,?_,?_⟩
  · have h4 := h.trans (Nat.pow_le_pow_left h2 7)
    rw [mul_pow] at h4
    exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 128)
  · by_cases h4 : r = 2
    · subst r
      decide
    have h5 : 3 ≤ r := by omega
    nlinarith [Nat.pow_le_pow_left h3 2, Nat.mul_le_mul h5 h5]

theorem sampleRound (N : Network V) (P : Finset (V × V)) (r m : ℕ)
    (hn : 0 < Fintype.card V) (hr : 0 < r)
    (he : Fintype.card V ≤ r^5*(m+1)) (hp : P.card*m ≤ Fintype.card V*r^2) :
    ∃ H Q, N.Valid H ∧ H.card ≤ 339747843 * (Fintype.card V*r^2) ∧
      Q ⊆ P ∧ 128*Q.card ≤ P.card ∧ ∀ z ∈ P, z ∉ Q → N.Good H z 4 := by
  let n := Fintype.card V
  suffices h : ∃ (C : Finset (Fin (r^2*(n/r^4+1)))) (L : Finset (Fin (r^2*(m+1)))), ∃ K,
      C.card = min 4608 (r^2*(n/r^4+1)) ∧ L.card = min 9216 (r^2*(m+1)) ∧
      N.Trial P 4 (339747843*(Fintype.card V*r^2))
        ((Bernoulli.accepts V C (9216*r^2)) ×ˢ (Bernoulli.accepts V L (18432*r^3))) K by
    obtain ⟨_,_,_,_,_,ht⟩ := h
    exact ht.slack
  refine N.trialFour P (r^2) (r^3) m (n/r^4) hn ?_ ?_ hp ?_
  · rw [← Nat.mul_assoc,show r^2*r^2 = r^4 by ring]
    exact (Nat.lt_mul_div_succ n (by positivity : 0 < r^4)).le
  · rw [← Nat.mul_assoc,show r^3*r^2 = r^5 by ring]
    exact he
  · calc
      r^3*r^3*(n/r^4) = r^4*(n/r^4)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)

theorem sampledFour (N : Network V) (P : Finset (V × V)) (r : ℕ) (h : P.card ≤ r^7) :
    ∃ H, N.Spans P H 4 ∧ H.card ≤ 679495686 * (Fintype.card V*r^2) := by
  induction r using Nat.strong_induction_on generalizing P with
  | h r ih =>
    by_cases hz : P = ∅
    · subst P
      exact ⟨∅,by simp [Spans,Valid],by simp⟩
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    have hr : 0 < r := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at h
      simp only [zero_pow (by decide : (7 : ℕ) ≠ 0)] at h
      omega
    obtain ⟨z,_⟩ := nonempty_iff_ne_empty.mpr hz
    have hn := Fintype.card_pos_iff.mpr (Nonempty.intro z.1)
    let n := Fintype.card V
    have he := (Nat.lt_mul_div_succ n (by positivity : 0 < r^5)).le
    have hm : P.card*(n/r^5) ≤ n*r^2 := by
      calc
        _ ≤ r^7*(n/r^5) := Nat.mul_le_mul_right _ h
        _ = r^5*(n/r^5)*r^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
    obtain ⟨H,Q,hH,hc,_,hq,hg⟩ := N.sampleRound P r _ hn hr he hm
    obtain ⟨t,ht,hp',hs⟩ := halfSeventh r Q.card hr (hq.trans h)
    obtain ⟨K,hK,hk⟩ := ih t ht Q hp'
    refine ⟨H ∪ K,join hH hK hg,?_⟩
    have hh := Nat.mul_le_mul_left (Fintype.card V) hs
    rw [Nat.mul_left_comm] at hh
    have hh' := card_union_le H K
    omega

/-- Theorem 1.4. Pairwise +4W with O(n p^(2/7)) edges. -/
theorem sampled14 (N : Network V) (P : Finset (V × V)) :
    ∃ H, N.Spans P H 4 ∧ H.card^7 ≤ 2717982744^7 * (Fintype.card V)^7 * P.card^2 := by
  by_cases hz : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  obtain ⟨r,_,hp,hr⟩ := rounding P.card 7 (by decide) (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  obtain ⟨H,hH,hc⟩ := N.sampledFour P r hp
  refine ⟨H,hH,(Nat.pow_le_pow_left hc 7).trans ?_⟩
  calc
    _ = (679495686 * Fintype.card V)^7 * (r^7)^2 := by ring
    _ ≤ (679495686 * Fintype.card V)^7 * (2^7 * P.card)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)
    _ = _ := by ring

end LocalError.Network
