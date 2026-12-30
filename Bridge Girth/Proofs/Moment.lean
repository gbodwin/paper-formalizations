import OrderedCount
set_option autoImplicit false
namespace Bridge.Clean.Time

/-- Local reflection bounds on the weighted counts indexed by cyclic distance.
The odd offsets at the ends vanish because each tile uses four labels. -/
structure Reflection (i : Nat) (w : Nat → Nat) : Prop where
  ends : w 1 = 0 ∧ w (2*i-1) = 0
  mirror : w 2 = w (2*i-2)
  even : ∀ j, 2 ≤ j → j < i-1 →
    2*w (2*j) ≤ w (2*(j-1)) + w (2*(j+1))
  odd : ∀ j, 1 ≤ j → j < i-1 →
    2*w (2*j+1) ≤ w (2*j) + w (2*(j+1))

theorem Reflection.peak {i : Nat} {w : Nat → Nat} (h : Reflection i w)
    (big : 2 ≤ i) (l : Nat) (hl : 1 ≤ l) (hi : l < 2*i) : w l ≤ w 2 := by
  have ev : ∀ j, 1 ≤ j → j ≤ i-1 → w (2*j) ≤ w 2 := by
    have rise : ∀ j, 1 ≤ j → j ≤ i-1 → w 2 < w (2*j) → w (2*(j-1)) < w (2*j) := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro p q e
        by_cases z : j=0
        · subst j; exact False.elim (Nat.lt_irrefl _ e)
        rw [Nat.add_sub_cancel]
        by_cases r : w (2*j) ≤ w 2
        · omega
        have ne : j ≠ 1 := by intro s; subst j; exact r (Nat.le_refl _)
        have := ih (by omega) (by omega) (by omega)
        have := h.even j (by omega) (by omega)
        omega
    intro j hj hj'
    apply Nat.le_of_not_gt
    intro gt
    have grow : ∀ b, j ≤ b → b ≤ i-1 → w 2 < w (2*b) := by
      intro b
      induction b with
      | zero => omega
      | succ b ih =>
        intro n m
        by_cases eq : j=b+1
        · rw [← eq]; exact gt
        have u := ih (by omega) (by omega)
        have ne : b ≠ 1 := by intro e; subst b; exact Nat.lt_irrefl _ u
        have := rise b (by omega) (by omega) u
        have := h.even b (by omega) (by omega)
        omega
    have e := grow (i-1) hj' (Nat.le_refl _)
    rw [show 2*(i-1)=2*i-2 by omega,← h.mirror] at e
    exact Nat.lt_irrefl _ e
  rcases (show l=1 ∨ l=2*i-1 ∨ l=2*(l/2) ∨ (l=2*(l/2)+1 ∧ 1 ≤ l/2 ∧ l/2 < i-1)
      by omega) with a|a|a|⟨a,m,n⟩
  · rw [a,h.ends.1]; omega
  · rw [a,h.ends.2]; omega
  · rw [a]; exact ev _ (by omega) (by omega)
  have := ev (l/2) m (by omega)
  have := ev (l/2+1) (by omega) (by omega)
  have := h.odd _ m n
  rw [a]
  omega

/-- All quantities are scaled by one positive common denominator. -/
structure Counts (h N d : Nat) (c : Nat → Nat) (W : Nat → Nat → Nat) : Prop where
  nonzero : 0 < c h
  start : c 0 ≤ N*c h
  base : d*c 1 ≤ c 0
  cover : ∀ i, 2 ≤ i → i ≤ h →
    c i ≤ i * Dye.total (List.range (2*i-1)) (fun j => W i (j+1))
  reflect : ∀ i, 2 ≤ i → i ≤ h → Reflection i (W i)
  localBound : ∀ i, 2 ≤ i → i ≤ h → d*W i 2 ≤ 2*c (i-1)

variable {h N d : Nat} {c : Nat → Nat} {W : Nat → Nat → Nat}

theorem Counts.step (a : Counts h N d c W) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ h) :
    d*c i ≤ 4*h*h*c (i-1) := by
  by_cases e : i=1
  · subst i
    exact Nat.le_trans a.base (Nat.le_mul_of_pos_left _ (by
      apply Nat.mul_pos (Nat.mul_pos (by decide) hi) hi))
  have m := a.reflect i (by omega) hi
  have u := Dye.mon (s := List.range (2*i-1)) (f := fun j => W i (j+1))
    (g := fun _ => W i 2) (fun j hj => m.peak (by omega) _ (by omega)
      (by have := List.mem_range.mp hj; omega))
  rw [Dye.const,List.length_range] at u
  have bound := Nat.le_trans (a.cover i (by omega) hi)
    (Nat.mul_le_mul hi (Nat.le_trans u (Nat.mul_le_mul_right _ (show 2*i-1 ≤ 2*h by omega))))
  calc
    _ ≤ d*(h*(2*h*W i 2)) := Nat.mul_le_mul_left d bound
    _ = h*(2*h*(d*W i 2)) := by ac_rfl
    _ ≤ h*(2*h*(2*c (i-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (a.localBound i (by omega) hi))
    _ = _ := by rw [show 4=2*2 by rfl]; ac_rfl

theorem Counts.limit (a : Counts h N d c W) {b : Nat} (room : N ≤ b^h) (pos : 0 < h) :
    d ≤ 4*h*h*b := by
  have iter : ∀ i, i ≤ h → d^i*c i ≤ (4*h*h)^i*c 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro le
      have x := a.step (i+1) (by omega) le
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ]
      apply Nat.le_trans (Nat.mul_le_mul_left _ x)
      rw [Nat.add_sub_cancel,Nat.mul_left_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (by omega)))
      exact Nat.le_of_eq (by ac_rfl)
  have y := Nat.le_trans (iter h (Nat.le_refl _))
    (Nat.mul_le_mul_left _ (Nat.le_trans a.start (Nat.mul_le_mul_right _ room)))
  rw [← Nat.mul_assoc,← Nat.mul_pow] at y
  have z := Nat.le_of_mul_le_mul_right y a.nonzero
  exact Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge z (Nat.pow_lt_pow_left gt (by omega)))
end Bridge.Clean.Time
