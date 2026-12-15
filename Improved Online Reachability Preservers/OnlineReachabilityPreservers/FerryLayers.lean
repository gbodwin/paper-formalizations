import OnlineReachabilityPreservers.FerryDistance

/-! Sum separator inequalities over any interval of distance levels. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B H : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {u v : Label n p → ℕ} {f : Equiv.Perm (Label n p)} {W : Finset (Label n p)}

def size (E S : Finset (Point n p)) (v : Label n p → ℕ) (r : ℕ) :=
  (ball E S v r).card

theorem rises (E S : Finset (Point n p)) (v : Label n p → ℕ) :
    Monotone (size E S v) := by
  intro a b h
  exact card_le_card fun x m => mem_filter.mpr
    ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans h⟩

theorem layer (h : Minimum n p k C (mass rows) B) (ss : ∀ i, (rows i).Nodup)
    (legal : HalfBridgeFree (Before rows) k)
    (lim : Levels (Touch S) (Touch T) (Along (pieceIncidences rows univ)) H u v)
    (r : ℕ) :
    let M := mass rows
    let D := divisor M
    let A := size (pieceIncidences rows univ) S v
    min (A r) (M - A (r+1)) + 2*D*A r ≤
      2*D*A (r+1) + (2*D+1)*(M/(min n p+1))*loadAt u v r := by
  intro M D A
  let E := pieceIncidences rows univ
  let R := E \ ball E S v (r+1)
  have eq : R.card = M - A (r+1) := by
    exact (card_sdiff_of_subset (show ball E S v (r+1) ⊆ E from filter_subset _ _)).trans (by rw [show E.card = M from pieceIncidences_card ss univ];rfl)
  have up : A r ≤ A (r+1) := rises E S v (Nat.le_succ _)
  have maxA : A (r+1) ≤ M := (card_le_card (filter_subset _ _)).trans_eq (pieceIncidences_card ss univ)
  have fee := h.masked ss legal (filter_subset _ _) sdiff_subset
    (show A r + R.card ≤ M by omega)
    (shared lim Prod.snd Sum.inl (fun _ => .inl rfl) r)
    (shared lim Prod.fst Sum.inr (fun _ => .inr rfl) r)
  change min (A r) R.card ≤ 2*D*(M-A r-R.card) + (2*D+1)*_ at fee
  rw [eq,show M - A r - (M - A (r+1)) = A (r+1)-A r by omega] at fee
  have bound := fee.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2*D+1) (charge_one M u v r)) _)
  rw [mul_comm (loadAt u v r),← mul_assoc (2*D+1)] at bound
  have diff := congrArg (2*D * ·) (Nat.sub_add_cancel up)
  rw [Nat.mul_add] at diff
  omega

theorem interval {A L : ℕ → ℕ} {M D c : ℕ} (mono : Monotone A)
    (step : ∀ r, min (A r) (M - A (r+1)) + 2*D*A r ≤ 2*D*A (r+1) + c*L r)
    (a d : ℕ) :
    d*min (A a) (M - A (a+d)) + 2*D*A a ≤
      2*D*A (a+d) + c*(∑ i ∈ range d, L (a+i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,Nat.mul_add c,Nat.succ_mul,← Nat.add_assoc a d]
    have weak := Nat.mul_le_mul_left d (min_le_min (le_refl (A a))
      (Nat.sub_le_sub_left (mono (Nat.le_succ (a+d))) M))
    rw [Nat.succ_eq_add_one] at weak
    have lo := mono (Nat.le_add_right a d)
    have fee := step (a+d)
    omega

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
