import LocalError.ExactFour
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

theorem originalRateTwo (N : Network V) (P : Finset (V × V)) (r : ℕ) (h : P.card ≤ r^3) :
    ∃ H, N.Spans P H 2 ∧ H.card ≤ 6400 * (Fintype.card V*r) := by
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
    obtain ⟨_,_,_,ht⟩ := N.exactTwo P r _ hn (by rw [← mul_assoc,← pow_two]; exact he) hm
    obtain ⟨H,Q,hH,hc,_,hq,hg⟩ := ht.slack
    rw [← mul_assoc] at hc
    obtain ⟨t,ht,hp',hs⟩ := halfCube r Q.card hr (hq.trans h)
    obtain ⟨K,hK,hk⟩ := ih t ht Q hp'
    refine ⟨H ∪ K,join hH hK hg,?_⟩
    have hh := Nat.mul_le_mul_left (Fintype.card V) hs
    rw [Nat.mul_left_comm] at hh
    have hh' := card_union_le H K
    omega

theorem originalRate13 (N : Network V) (P : Finset (V × V)) :
    ∃ H, N.Spans P H 2 ∧ H.card^3 ≤ 12800^3 * (Fintype.card V)^3 * P.card := by
  by_cases hz : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  obtain ⟨r,_,hp,hr⟩ := rounding P.card 3 (by decide) (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  obtain ⟨H,hH,hc⟩ := N.originalRateTwo P r hp
  refine ⟨H,hH,(Nat.pow_le_pow_left hc 3).trans ?_⟩
  calc
    _ = (6400 * Fintype.card V)^3 * r^3 := by ring
    _ ≤ (6400 * Fintype.card V)^3 * (2^3 * P.card) := Nat.mul_le_mul_left _ hr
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


theorem scaledTrial (N : Network V) (P : Finset (V × V)) (r m : ℕ)
    (hn : 0 < Fintype.card V) (hr : 0 < r)
    (he : Fintype.card V ≤ r^5*(m+1)) (hp : P.card*m ≤ Fintype.card V*r^2)
    (hl : r^2*m ≤ Fintype.card V) :
    ∃ (Ω : Type) (S : Finset Ω) (K : Ω → Finset (Sym2 V)),
      N.ConstantTrial P 4 (153*(Fintype.card V*r^2)) S K := by
  let n := Fintype.card V
  by_cases h : n < r^2
  · obtain ⟨H,hv,hw,light⟩ := N.initLight (r^2)
    refine ⟨Unit,{()},fun _ => H,singleton_nonempty _,fun _ _ => ⟨hv,by omega⟩,?_⟩
    intro z _
    refine ⟨{()},Subset.rfl,by simp,?_⟩
    intro _ _ p _
    refine ⟨p,?_,le_add_of_nonneg_right (mul_nonneg (by norm_num) (peak_bound p).1)⟩
    intro e he'
    have adj := p.edges_subset_edgeSet he'
    clear he'
    induction e using Sym2.ind with
    | _ x y =>
      by_contra hno
      obtain ⟨A,ha,_⟩ := light x y (N.G.mem_edgeSet.mp adj) hno
      exact h.not_ge (ha.trans (card_le_univ _))
  let u := max m 1
  have hu : 0 < u := by unfold u;omega
  have ht : n ≤ r^2*(r^2*(n/r^4+1)) := by
    rw [← mul_assoc,show r^2*r^2 = r^4 by ring]
    exact (Nat.lt_mul_div_succ n (by positivity : 0 < r^4)).le
  have hcap : 2*(r^2*u) ≤ n*6 := by
    have hu' : r^2*u ≤ n := by
      unfold u
      rcases le_total m 1 with h'|h'
      · rw [max_eq_right h',mul_one];exact le_of_not_gt h
      · rw [max_eq_left h'];exact hl
    omega
  have he' : n ≤ 2*r^3*(r^2*u) := by
    apply he.trans
    rw [show 2*r^3*(r^2*u) = r^5*(2*u) by ring]
    exact Nat.mul_le_mul_left _ (by unfold u;omega)
  have hk : r^3*r^3*(n/r^4) ≤ n*r^2 := by
    calc
      r^3*r^3*(n/r^4) = r^4*(n/r^4)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
  obtain ⟨_,_,_,_,_,T⟩ := N.exactFour P (r^2) (r^3) m (n/r^4) u hn hu
    (by unfold u;omega) ht he' hcap hp hk
  exact ⟨_,_,_,T⟩

theorem originalRateFour (N : Network V) (P : Finset (V × V)) (r : ℕ) (h : P.card ≤ r^7) :
    ∃ H, N.Spans P H 4 ∧ H.card ≤ 122400 * (Fintype.card V*r^2) := by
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
    have hl : r^2*(n/r^5) ≤ n :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by decide : 2 ≤ 5))).trans
        (Nat.mul_div_le n _)
    obtain ⟨_,_,_,T⟩ := N.scaledTrial P r _ hn hr he hm hl
    obtain ⟨H,Q,hH,hc,_,hq,hg⟩ := T.slack
    rw [← mul_assoc] at hc
    obtain ⟨t,ht,hp',hs⟩ := halfSeventh r Q.card hr (hq.trans h)
    obtain ⟨K,hK,hk⟩ := ih t ht Q hp'
    refine ⟨H ∪ K,join hH hK hg,?_⟩
    have hh := Nat.mul_le_mul_left (Fintype.card V) hs
    rw [Nat.mul_left_comm] at hh
    have hh' := card_union_le H K
    omega

/-- Theorem 1.4. Pairwise +4W with O(n p^(2/7)) edges. -/
theorem originalRate14 (N : Network V) (P : Finset (V × V)) :
    ∃ H, N.Spans P H 4 ∧ H.card^7 ≤ 489600^7 * (Fintype.card V)^7 * P.card^2 := by
  by_cases hz : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  obtain ⟨r,_,hp,hr⟩ := rounding P.card 7 (by decide) (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  obtain ⟨H,hH,hc⟩ := N.originalRateFour P r hp
  refine ⟨H,hH,(Nat.pow_le_pow_left hc 7).trans ?_⟩
  calc
    _ = (122400 * Fintype.card V)^7 * (r^7)^2 := by ring
    _ ≤ (122400 * Fintype.card V)^7 * (2^7 * P.card)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)
    _ = _ := by ring

theorem originalRateAll (N : Network V) (r j : ℕ)
    (hn : 0 < Fintype.card V) (hr : 0 < r) (h : Fintype.card V ≤ r^5) :
    ∃ (Ω : Type) (D E : Finset Ω) (K : Ω → Finset (Sym2 V)),
      D.Nonempty ∧ E ⊆ D ∧ 128^j * E.card ≤ (Fintype.card V)^2 * D.card ∧
      (∀ f ∈ D, N.Valid (K f) ∧ (K f).card ≤ j*(61200*(Fintype.card V*r^2))) ∧
      ∀ f ∈ D, f ∉ E → N.Spans univ (K f) 4 := by
  obtain ⟨_,_,_,T⟩ := N.scaledTrial univ r 0 hn hr (by simpa using h) (by simp) (by simp)
  have amp := T.amplify 400 (by
    rw [show (400 : ℕ) = 200*2 by rfl,pow_mul,pow_mul]
    decide)
  obtain ⟨_,hd,hk,E,hs,hf,hg⟩ := amp.repeatBound j
  rw [card_univ,Fintype.card_prod,← pow_two] at hf
  refine ⟨_,_,E,_,hd,hs,hf,?_,hg⟩
  intro f hm
  obtain ⟨hv,hc⟩ := hk f hm
  rw [← mul_assoc 400] at hc
  exact ⟨hv,hc⟩

theorem originalRate15 (N : Network V) :
    ∃ H, N.Spans univ H 4 ∧
      H.card^5 ≤ (244800 * ((Fintype.card V ^ 2).log2 + 1))^5 * (Fintype.card V)^7 := by
  let n := Fintype.card V
  by_cases hn : 0 < n
  · obtain ⟨r,hr,hp,hu⟩ := rounding n 5 (by decide) hn
    let j := (n^2).log2 + 1
    have h : n^2 < 128^j :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 128) j)
    obtain ⟨Ω,D,E,K,hD,_,hf,hk,hg⟩ := N.originalRateAll r j hn hr hp
    have hno : ¬D ⊆ E := by
      intro sub
      have he := (Nat.mul_le_mul_left (128^j) (card_le_card sub)).trans hf
      exact (not_lt_of_ge he) (Nat.mul_lt_mul_of_pos_right h (card_pos.mpr hD))
    obtain ⟨f,hf,he⟩ := not_subset.mp hno
    refine ⟨K f,hg f hf he,(Nat.pow_le_pow_left (hk f hf).2 5).trans ?_⟩
    change (j*(61200*(n*r^2)))^5 ≤ (244800*j)^5*n^7
    calc
      _ = (61200*j*n)^5*(r^5)^2 := by ring
      _ ≤ (61200*j*n)^5*(2^5*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
      _ = _ := by ring
  · have h : (univ : Finset (V × V)) = ∅ := by
      apply card_eq_zero.mp
      rw [card_univ,Fintype.card_prod,show Fintype.card V = 0 by omega,zero_mul]
    rw [h]
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
end LocalError.Network
