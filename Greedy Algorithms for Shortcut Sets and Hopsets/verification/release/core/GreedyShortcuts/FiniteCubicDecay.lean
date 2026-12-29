import GreedyShortcuts.FiniteQuadraticDecay

/-! Cubic natural decay is quadratic reciprocal decay of the squared account.
A separate positive-step floor yields an exact rounded two-block bound. -/
namespace GreedyShortcuts.FinitePotential

theorem cubic_reciprocal_decay_prefix (P : ℕ → ℕ) (K : ℕ) (hmono : Antitone P)
    (n : ℕ) (hcube : ∀ i ≤ n,(P i)^3≤K*(P i-P (i+1))) :
    (n+1)*(P n)^2≤K := by
  have hsqmono : Antitone (fun i => (P i)^2) := fun i j hij =>
    Nat.pow_le_pow_left (hmono hij) 2
  apply reciprocal_decay_prefix (fun i => (P i)^2) K hsqmono n
  intro i hi
  have hle := hmono (Nat.le_succ i)
  have hsub := Nat.sub_add_cancel hle
  have hsqsub := Nat.sub_add_cancel (Nat.pow_le_pow_left hle 2)
  have hdiff : P i*(P i-P (i+1))≤(P i)^2-(P (i+1))^2 := by nlinarith
  have hmul := Nat.mul_le_mul_left (P i) (hcube i hi)
  have hright := Nat.mul_le_mul_left K hdiff
  nlinarith

theorem cubic_reciprocal_decay (P : ℕ → ℕ) (K : ℕ) (hmono : Antitone P)
    (hcube : ∀ i,(P i)^3≤K*(P i-P (i+1))) (n : ℕ) :
    (n+1)*(P n)^2≤K :=
  cubic_reciprocal_decay_prefix P K hmono n (fun i _ => hcube i)

/-- Cubic reciprocal decay followed by a uniform active-step floor. -/
theorem zero_after_cubic_floor_with_constants (P : ℕ → ℕ) (S R F C c : ℕ)
    (hR : 0 < R) (hc : 0 < c) (hcC : c ≤ C) (hscale : R^3 ≤ F) (hmono : Antitone P)
    (hcube : ∀ i, (P i)^3 ≤ C*S^3*(P i-P (i+1)))
    (hfloor : ∀ i, 0 < P i → F ≤ c*(P i-P (i+1))) :
    P (2*(C*S/R^2+1)) = 0 := by
  let B := C*S/R^2+1
  have hBR : C*S ≤ B*R^2 := by
    have hmod := Nat.mod_lt (C*S) (pow_pos hR 2)
    have hdiv := Nat.mod_add_div (C*S) (R^2)
    dsimp [B]
    nlinarith
  have hrec := cubic_reciprocal_decay P (C*S^3) hmono hcube B
  have hmiddle : P B≤S*R := by
    have hm := Nat.mul_le_mul_left (S^2) hBR
    have hh : (B+1)*(P B)^2≤(B+1)*(S*R)^2 := by nlinarith
    have hs := Nat.le_of_mul_le_mul_left hh (Nat.zero_lt_succ B)
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hs
  have hbudget : c*S*R ≤ B*F := by
    have hm := Nat.mul_le_mul_right R hBR
    have hs := Nat.mul_le_mul_left B hscale
    have hb := Nat.mul_le_mul_right (S*R) hcC
    nlinarith
  by_contra hne
  have hp : 0<P (2*B) := Nat.pos_of_ne_zero hne
  have hsum : ∀ j,j≤B → c*P (B+j)+j*F≤c*P B := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        have hi := ih (by omega)
        have hpos : 0<P (B+j) := hp.trans_le (hmono (by omega : B+j≤2*B))
        have hd := hfloor (B+j) hpos
        have hm : P (B+(j+1))≤P (B+j) := hmono (by omega)
        have he := Nat.add_sub_of_le hm
        have hec := congrArg (fun z : ℕ => c*z) he
        simp only [Nat.add_assoc] at hd hec
        nlinarith
  have hlast := hsum B (Nat.le_refl _)
  have he : B+B=2*B := by omega
  rw [he] at hlast
  nlinarith [Nat.mul_pos hc hp,Nat.mul_le_mul_left c hmiddle]

/-- For every positive R with R³≤D², cubic decay plus the active D² floor
stops after 2*(256*S/R²+1) rounds. -/
theorem zero_after_cubic_floor (P : ℕ → ℕ) (S D R : ℕ) (hR : 0<R)
    (hscale : R^3≤D^2) (hmono : Antitone P)
    (hcube : ∀ i,(P i)^3≤256*S^3*(P i-P (i+1)))
    (hfloor : ∀ i,0<P i → D^2≤25*(P i-P (i+1))) :
    P (2*(256*S/R^2+1))=0 :=
  zero_after_cubic_floor_with_constants P S R (D^2) 256 25 hR (by decide) (by decide) hscale hmono hcube hfloor

theorem zero_after_cubic_active_floor (P : ℕ → ℕ) (S D C : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hmono : Antitone P) (hcube : ∀ i, (P i)^3 ≤ C*S^3*(P i-P (i+1)))
    (hfloor : ∀ i, 0 < P i → D^3 ≤ C*(P i-P (i+1))) : P (2*(C*S/D^2+1)) = 0 :=
  zero_after_cubic_floor_with_constants P S D (D^3) C C hD hC le_rfl le_rfl hmono hcube hfloor

end GreedyShortcuts.FinitePotential
