import OnlineReachabilityPreservers.PowerProjection

/-! Count dyadic degree classes relative to an occupied mean. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset

private theorem log_gap {x y D : ℕ} (le : 2*y ≤ D*x) :
    Nat.log 2 y ≤ Nat.log 2 x + Nat.log 2 D := by
  by_cases z : y = 0
  · simp [z]
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  have mul := Nat.mul_lt_mul_of_lt_of_lt b a
  rw [← pow_add,show Nat.log 2 D + 1 + (Nat.log 2 x + 1) =
    Nat.log 2 x + Nat.log 2 D + 1 + 1 by omega,pow_succ] at mul
  have lt : y < 2^(Nat.log 2 x + Nat.log 2 D + 1) := by omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow z lt)

variable {E A : Type*} [DecidableEq A] {S R : Finset E} {D : ℕ} {f : E → A}

/-- Either the mass itself is small or every fiber satisfies a scaled cap. -/
def BandLimit (S : Finset E) (f : E → A) (D : ℕ) : Prop :=
  S.card ≤ D ∨ ∀ y, 16*((S.image f).card * projectionFiberCard S f y) ≤ D*S.card

theorem BandLimit.restrict (bound : BandLimit S f D) (sub : R ⊆ S) (hit : R.Nonempty)
    (scale : S.card*(R.image f).card ≤ R.card*(S.image f).card) : BandLimit R f D := by
  rcases bound with low|cap
  · exact .inl ((card_le_card sub).trans low)
  right
  intro y
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (hit.mono sub))
  calc
    _ = 16*(S.card*(R.image f).card)*projectionFiberCard R f y := by ring
    _ ≤ 16*(R.card*(S.image f).card)*projectionFiberCard S f y :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ scale) (card_le_card (filter_subset_filter _ sub))
    _ = (16*((S.image f).card*projectionFiberCard S f y))*R.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right R.card (cap y)).trans_eq (by ring)

theorem BandLimit.window (bound : BandLimit S f D) (sub : R ⊆ S) (many : S.card ≤ 4*R.card)
    {H : Finset E} (high : ∀ x ∈ H, R.card ≤ 2*(R.image f).card*projectionFiberCard R f (f x))
    (hit : H.Nonempty) (active : R.Nonempty) :
    ∃ a, ∀ x ∈ H, Nat.log 2 (projectionFiberCard R f (f x)) ∈ Icc a (a+Nat.log 2 D) := by
  obtain ⟨z,hz,low⟩ := exists_min_image H (fun x => Nat.log 2 (projectionFiberCard R f (f x))) hit
  refine ⟨_,fun x hx => mem_Icc.mpr ⟨low x hx,?_⟩⟩
  rcases bound with small|cap
  · exact (Nat.log_mono_right ((card_filter_le ..).trans ((card_le_card sub).trans small))).trans
      (Nat.le_add_left ..)
  have h := high z hz
  apply log_gap
  apply Nat.le_of_mul_le_mul_left _ (show 0<8*(S.image f).card from
    Nat.mul_pos (by decide) (card_pos.mpr ((active.mono sub).image f)))
  calc
    _ = 16*((S.image f).card*projectionFiberCard R f (f x)) := by ring
    _ ≤ 16*((S.image f).card*projectionFiberCard S f (f x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub)))
    _ ≤ D*S.card := cap _
    _ ≤ D*(4*(2*(R.image f).card*projectionFiberCard R f (f z))) :=
      Nat.mul_le_mul_left _ (many.trans (Nat.mul_le_mul_left _ h))
    _ ≤ D*(4*(2*(S.image f).card*projectionFiberCard R f (f z))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (card_le_card (image_mono f sub)))))
    _ = _ := by ring

end OnlineReachabilityPreservers
