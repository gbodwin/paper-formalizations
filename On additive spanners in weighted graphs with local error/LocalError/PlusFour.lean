import LocalError.Slack

namespace LocalError.Network
open Finset

theorem rounding (p k : ℕ) (h : 0 < k) (hp : 0 < p) :
    ∃ r : ℕ, 0 < r ∧ p ≤ r^k ∧ r^k ≤ 2^k*p := by
  have hex : ∃ r : ℕ, p ≤ r^k :=
    ⟨p,by simpa using Nat.pow_le_pow_right hp h⟩
  have hm := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he,zero_pow h.ne'] at hm
    omega
  | succ r =>
    refine ⟨r+1,by omega,he ▸ hm,?_⟩
    by_cases hz : r = 0
    · subst r
      simp only [Nat.zero_add,one_pow]
      exact Nat.succ_le_of_lt (by positivity)
    have hr : r^k < p := Nat.lt_of_not_ge (Nat.find_min hex (m := r) (by omega))
    calc
      (r+1)^k ≤ (2*r)^k := Nat.pow_le_pow_left (by omega) _
      _ = 2^k*r^k := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hr.le

private theorem half (r p : ℕ) (hr : 0 < r) (h : 128*p ≤ r^7) :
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

variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V}

omit [Fintype V] in
theorem join {P Q : Finset (V × V)} {H K : Finset (Sym2 V)} {c : ℝ}
    (hH : N.Valid H) (hK : N.Spans Q K c)
    (h : ∀ z ∈ P, z ∉ Q → N.Good H z c) : N.Spans P (H ∪ K) c := by
  refine ⟨hH.union hK.1,?_⟩
  intro z hz p hp
  by_cases hq : z ∈ Q
  · exact (hK.2 _ hq p hp).mono subset_union_right
  exact (h _ hz hq p hp).mono subset_union_left

theorem roundFour (N : Network V) (P : Finset (V × V)) (r m : ℕ)
    (hn : 0 < Fintype.card V) (hr : 0 < r)
    (he : Fintype.card V ≤ r^5*(m+1)) (hp : P.card*m ≤ Fintype.card V*r^2) :
    ∃ H Q, N.Valid H ∧ H.card ≤ 21235971 * (Fintype.card V*r^2) ∧
      Q ⊆ P ∧ 128*Q.card ≤ P.card ∧ ∀ z ∈ P, z ∉ Q → N.Good H z 4 := by
  let n := Fintype.card V
  refine N.slackFour P (r^2) (r^3) m (n/r^4) hn ?_ ?_ hp ?_
  · rw [← Nat.mul_assoc,show r^2*r^2 = r^4 by ring]
    exact (Nat.lt_mul_div_succ n (by positivity : 0 < r^4)).le
  · rw [← Nat.mul_assoc,show r^3*r^2 = r^5 by ring]
    exact he
  · calc
      r^3*r^3*(n/r^4) = r^4*(n/r^4)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)

theorem plusFour (N : Network V) (P : Finset (V × V)) (r : ℕ) (h : P.card ≤ r^7) :
    ∃ H, N.Spans P H 4 ∧ H.card ≤ 42471942 * (Fintype.card V*r^2) := by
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
    obtain ⟨H,Q,hH,hc,_,hq,hg⟩ := N.roundFour P r _ hn hr he hm
    obtain ⟨t,ht,hp',hs⟩ := half r Q.card hr (hq.trans h)
    obtain ⟨K,hK,hk⟩ := ih t ht Q hp'
    refine ⟨H ∪ K,join hH hK hg,?_⟩
    have hh := Nat.mul_le_mul_left (Fintype.card V) hs
    rw [Nat.mul_left_comm] at hh
    have hh' := card_union_le H K
    omega

/-- Theorem 1.4. Pairwise +4W with O(n p^(2/7)) edges. -/
theorem theorem14 (N : Network V) (P : Finset (V × V)) :
    ∃ H, N.Spans P H 4 ∧ H.card^7 ≤ 169887768^7 * (Fintype.card V)^7 * P.card^2 := by
  by_cases hz : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  obtain ⟨r,_,hp,hr⟩ := rounding P.card 7 (by decide) (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  obtain ⟨H,hH,hc⟩ := N.plusFour P r hp
  refine ⟨H,hH,(Nat.pow_le_pow_left hc 7).trans ?_⟩
  calc
    _ = (42471942 * Fintype.card V)^7 * (r^7)^2 := by ring
    _ ≤ (42471942 * Fintype.card V)^7 * (2^7 * P.card)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)
    _ = _ := by ring

end LocalError.Network
