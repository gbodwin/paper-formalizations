import Better.StripBarrier
namespace Better.Balls.Strip
open Finset
variable {u j b D : ℕ}

abbrev Space (u : ℕ) := Node (u^32-1) (u^8)
abbrev family (p : Bool) (u : ℕ) := net p (u^32-1) (u^8)

theorem count (hu : 40000 ≤ u) : Fintype.card (Space u) = u^40 := by
  have pos : 0 < u := by omega
  unfold Space
  rw [size,Nat.sub_add_cancel (show 1 ≤ u^32 from pow_pos pos _)]
  ring

theorem scale (hu : 40000 ≤ u) (hj : 0 < j)
    (dil : D^(14*j) ≤ u^40) (lo : 8*u^40 ≤ b^7*(u^4)^3)
    (hi : b^7*(u^4)^3 ≤ 1024*u^40) :
    u^4 ≤ b ∧ b ≤ 3*u^4 ∧ D ≤ u^3 ∧ b^3*D ≤ 27*u^15 := by
  have pos : 0 < u := by omega
  have minb : u^4 ≤ b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (u^4)^3 by positivity)
    calc
      _ = u^40 := by ring
      _ ≤ _ := by omega
  have maxb : b ≤ 3*u^4 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (u^4)^3 by positivity)
    calc
      _ ≤ 1024*u^40 := hi
      _ ≤ 2187*u^40 := by omega
      _ = _ := by ring
  have maxd : D ≤ u^3 := by
    by_cases zero : D = 0
    · omega
    apply (Nat.pow_le_pow_iff_left (by decide : 14 ≠ 0)).mp
    calc
      D^14 ≤ D^(14*j) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ u^40 := dil
      _ ≤ u^42 := Nat.pow_le_pow_right pos (by decide)
      _ = _ := by ring
  exact ⟨minb,maxb,maxd,(Nat.mul_le_mul (Nat.pow_le_pow_left maxb 3) maxd).trans
    (by ring_nf; exact le_rfl)⟩

theorem enough (hu : 40000 ≤ u) : 216*u^15 ≤ u^32-1 := by
  have pos : 0 < u := by omega
  have h : 216*u^15 < u^32 := by
    calc
      _ < u*u^15 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = u^16 := by ring
      _ ≤ _ := Nat.pow_le_pow_right pos (by decide)
  omega

theorem cap (hu : 40000 ≤ u) (p : Bool) (c : Space u)
    {s : ℕ} (small : s ≤ 270*u^15) :
    (ball (family p u) c s).card ≤ 541*u^23 := by
  have pos : 0 < u^15 := pow_pos (by omega) _
  calc
    _ ≤ (2*s+1)*u^8 := ball_upper p c s
    _ ≤ (541*u^15)*u^8 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem below_huge (hu : 40000 ≤ u) (minb : u^4 ≤ b) :
    64*(541*u^23) < b^4*(u^4)^2 := by
  have pos : 0 < u := by omega
  calc
    _ = 34624*u^23 := by ring
    _ < u*u^23 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (u^4)^4*(u^4)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left minb 4)

theorem impossible (hu : 40000 ≤ u) {k : ℕ}
    (mass : u^40 ≤ (k+1)*(541*u^23)) (few : k^2 ≤ 541*u^23*(u^4)^2) : False := by
  have pos : 0 < u := by omega
  have limit : k ≤ 24*u^16 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ 541*u^23*(u^4)^2 := few
      _ = 541*u^31 := by ring
      _ ≤ 576*u^32 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide))
      _ = _ := by ring
  have pow : 0 < u^16 := by positivity
  apply mass.not_gt
  calc
    _ ≤ (25*u^16)*(541*u^23) := Nat.mul_le_mul_right _ (by omega)
    _ = 13525*u^39 := by ring
    _ < u*u^39 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by ring

theorem no_design (hu : 40000 ≤ u) (hj : 0 < j) (p : Bool) :
    ¬HasDesign (family p u) j (u^4) := by
  rintro ⟨b,D,_,_,dil,_,lo,hi,⟨A⟩⟩
  rw [count hu] at dil lo hi
  obtain ⟨minb,_,_,bound⟩ := scale hu hj dil lo hi
  have pos : 0 < Fintype.card (Space u) := by rw [count hu]; exact pow_pos (by omega) _
  obtain ⟨k,mass,few⟩ := A.limit pos (fun x => cap hu p x (by omega))
    (fun x => cap hu p x (by omega)) (below_huge hu minb)
  rw [count hu] at mass
  exact impossible hu mass few
end Better.Balls.Strip
