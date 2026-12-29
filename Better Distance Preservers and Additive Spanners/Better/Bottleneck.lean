import Better.Cover

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V]

theorem volume_step (G : SimpleGraph V) (v : V) (s : ℕ) :
    (ball G v (s+1)).card = (ball G v s).card + (layer G v (s+1)).card := by
  classical
  have sub : ball G v s ⊆ ball G v (s+1) := ball_mono (by omega)
  have e : ball G v (s+1) \ ball G v s = layer G v (s+1) := by
    ext x
    rw [mem_sdiff,in_ball,in_ball,in_layer]
    constructor
    · rintro ⟨le,gt⟩
      obtain ⟨n,eq,hn⟩ := ENat.le_natCast_iff.mp le
      rw [eq,ENat.natCast_le_natCast] at gt
      rw [eq,show n = s+1 by omega]
    intro h
    rw [h,ENat.natCast_le_natCast,ENat.natCast_le_natCast]
    omega
  rw [← e,Nat.add_comm (ball G v s).card,card_sdiff_add_card_eq_card sub]

/-- Use the current ball size in the non-bottleneck condition. The
weaker recurrence using just the previous size loses uniformity in E
when the starting volume is small. -/
theorem grow_step {x y d E k : ℕ} (hy : y = x+d) (pos : 0 < y)
    (thick : y*E^3 ≤ d^4) (ih : k^4*E^3 ≤ 16^4*x^3) :
    (k+1)^4*E^3 ≤ 16^4*y^3 := by
  have diff : x^3 + y^2*d ≤ y^3 := by
    rw [hy]
    nlinarith [Nat.zero_le (x^2*d),Nat.zero_le (x*d^2)]
  by_cases z : k = 0
  · subst k
    have r : E^3 ≤ y^3 := by
      apply Nat.le_of_mul_le_mul_left _ pos
      apply thick.trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_left (by omega) _
    simp only [zero_add,one_pow,one_mul]
    exact r.trans (Nat.le_mul_of_pos_left _ (by decide))
  have a : k^4*E^3 ≤ 16^4*y^3 := ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have b : k^3*E^3 ≤ 16^3*y^2*d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (k^4*E^3)^3 * (y*E^3) := by ring
      _ ≤ (16^4*y^3)^3*d^4 := Nat.mul_le_mul (Nat.pow_le_pow_left a _) thick
      _ = _ := by ring
  have lt : (k+1)^4 ≤ k^4 + 16*k^3 := by
    have h1 : 1 ≤ k := by omega
    have h2 := Nat.le_self_pow (by decide : 2 ≠ 0) k
    have h3 := Nat.pow_le_pow_right h1 (by decide : 2 ≤ 3)
    nlinarith
  calc
    _ ≤ (k^4+16*k^3)*E^3 := Nat.mul_le_mul_right _ lt
    _ = k^4*E^3 + 16*(k^3*E^3) := by ring
    _ ≤ _ := (Nat.add_le_add ih (Nat.mul_le_mul_left 16 b)).trans (by
      convert Nat.mul_le_mul_left (16^4) diff using 1
      ring)

/-- Lemma 14 in integer powers. The large alternative is equivalent to
volume at least (r/16)^(4/3) times E. -/
theorem lemma_fourteen (G : SimpleGraph V) (v : V) (r E : ℕ) :
    r^4*E^3 ≤ 16^4*(ball G v (2*r)).card^3 ∨
    ∃ s, r < s ∧ s ≤ 2*r ∧ (layer G v s).card^4 ≤ (ball G v s).card*E^3 := by
  by_cases h : ∃ s, r < s ∧ s ≤ 2*r ∧ (layer G v s).card^4 ≤ (ball G v s).card*E^3
  · exact Or.inr h
  push Not at h
  have grow (k : ℕ) (hk : k ≤ r) : k^4*E^3 ≤ 16^4*(ball G v (r+k)).card^3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply grow_step (volume_step G v (r+k)) (card_pos.mpr ⟨v,center⟩)
      · exact (h (r+k+1) (by omega) (by omega)).le
      · exact ih (by omega)
  left
  rw [two_mul]
  exact grow r le_rfl



/-- A square-growth variant for Section 3.4, using a current-layer
test strong enough for all 0 ≤ a ≤ 1 and a+b ≥ 1. -/
theorem scaled_layer (G : SimpleGraph V) (v : V) (r b Q : ℕ) (_hb : 0 < b) :
    r^2*Q ≤ 16*(ball G v (2*r)).card*b^3 ∨
    ∃ s, r < s ∧ s ≤ 2*r ∧ (layer G v s).card^2*b^3 ≤ (ball G v s).card*Q := by
  by_cases h : ∃ s, r < s ∧ s ≤ 2*r ∧ (layer G v s).card^2*b^3 ≤ (ball G v s).card*Q
  · exact Or.inr h
  push Not at h
  have grow (k : ℕ) (hk : k ≤ r) : k^2*Q ≤ 16*(ball G v (r+k)).card*b^3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]
      let x := (ball G v (r+k)).card
      let d := (layer G v (r+k+1)).card
      have thick : (x+d)*Q < d^2*b^3 := by
        have t := h (r+k+1) (by omega) (by omega)
        rwa [volume_step] at t
      rw [volume_step]
      change (k+1)^2*Q ≤ 16*(x+d)*b^3
      have old : k^2*Q ≤ 16*x*b^3 := ih (by omega)
      by_cases zero : k = 0
      · subst k
        have dp : 0 < d := by by_contra! bad; rw [Nat.eq_zero_of_le_zero bad] at thick; simp at thick
        have u : Q ≤ d*b^3 := by
          apply Nat.le_of_mul_le_mul_left _ dp
          exact (Nat.mul_le_mul_right _ (Nat.le_add_left d x)).trans
            (thick.le.trans (by ring_nf; exact le_rfl))
        simp only [zero_add,one_pow,one_mul]
        exact u.trans (Nat.mul_le_mul_right _ (by omega))
      have bound : k*Q ≤ 4*d*b^3 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        have t := Nat.mul_le_mul_right Q old
        have t' : x*Q ≤ d^2*b^3 :=
          (Nat.mul_le_mul_right _ (Nat.le_add_right x d)).trans thick.le
        calc
          _ = k^2*Q*Q := by ring
          _ ≤ _ := t.trans (by convert Nat.mul_le_mul_left (16*b^3) t' using 1 <;> ring)
      have base : (k+1)^2 ≤ k^2 + 4*k := by nlinarith [show 1 ≤ k by omega]
      exact (Nat.mul_le_mul_right _ base).trans (by
        convert Nat.add_le_add old (Nat.mul_le_mul_left 4 bound) using 1 <;> ring)
  left
  rw [two_mul]
  exact grow r le_rfl
end Better.Balls
