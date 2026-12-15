import OnlineReachabilityPreservers.ZoneNectarMargin

/-! The smaller budget comes first in both tests. The gap in certified masses is unbounded even after allowing every dimension in the earlier lifted power criterion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


variable {s u : ℕ}

theorem stronger (hq : 2 ≤ q) (hs : 4 ≤ s) (large : A+32*s^3 = 128*s^4)
    (left : a = q^A) (right : b = q^(64*s^4+48*s^3)) :
    Prism.Test b a (q^(32*s^2)*a) := by
  have ord : 128*s^3 ≤ A := by
    have := Nat.mul_le_mul_left (s^3) hs
    nlinarith
  have gap : q^(128*s^3)*a ≤ b^2 := by
    rw [left,right,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  apply scale (by rw [left];positivity) (by omega : 0 < q) (by positivity) ord left.le gap
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (margin hs large))

theorem outside (hq : 2 ≤ q) (hs : 4 ≤ s) (large : A+32*s^3 = 128*s^4)
    (left : a = q^A) (right : b = q^(64*s^4+48*s^3)) (gain : u+s = 32*s^2) :
    ¬ LiftedPowerRange b a (q^u*a) := by
  rintro ⟨h,_,fit⟩
  let r := (h+1)*(h+2)
  have ha : 0 < a := by rw [left];positivity
  have gap : b^2 = q^(128*s^3)*a := by
    rw [left,right,← pow_add,← pow_mul]
    congr 1
    nlinarith
  have cmp : 128*s^3*(h+1)+r < A+u*r := obstruction hs large gain (h+1)
  have strict := Nat.pow_lt_pow_right (show 1 < q from hq) cmp
  apply (not_lt_of_ge (Nat.mul_le_mul_left a fit))
  calc
    _ ≤ a*(q^r*b^(2*h+2)*a^(h*(h+2))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)))
    _ = q^(128*s^3*(h+1)+r)*a^r := by
      rw [show 2*h+2 = 2*(h+1) by ring,pow_mul b,gap]
      unfold r
      simp only [mul_pow,← pow_mul]
      ring
    _ < q^(A+u*r)*a^r := Nat.mul_lt_mul_of_pos_right strict (by positivity)
    _ = a*(q^u*a)^r := by rw [pow_add,← left,pow_mul,mul_pow];ring

theorem reverse (ha : 0 < a) (thin : b^3 ≤ a^2) (dense : 2*a < M) :
    ¬ LiftedPowerRange a b M := by
  rintro ⟨h,ph,fit⟩
  let r := (h+1)*(h+2)
  have cap : a^(2*h+2)*b^(h*(h+2)) ≤ a^r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = a^((2*h+2)*3)*(b^3)^(h*(h+2)) := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul];ring
      _ ≤ a^((2*h+2)*3)*(a^2)^(h*(h+2)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left thin _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add,← pow_mul]
        apply Nat.pow_le_pow_right ha
        unfold r
        nlinarith
  apply (not_lt_of_ge fit)
  rw [mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cap)
    (by rw [← mul_pow]; exact Nat.pow_lt_pow_left dense (by positivity))

theorem comparison (hq : 2 ≤ q) (hs : 4 ≤ s) (left : a = q^(128*s^4-32*s^3))
    (right : b = q^(64*s^4+48*s^3)) :
    let M := q^(32*s^2)*a
    let L := q^(32*s^2-s)*a
    M = q^s*L ∧ ¬ LiftedPowerRange b a L ∧ ¬ LiftedPowerRange a b L ∧
    ∃ v ≤ b, ∃ t ≤ a, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) 3 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps b a M clean := by
  intro M L
  have ha : 0 < a := by rw [left];positivity
  have hb : 0 < b := by rw [right];positivity
  have step := Nat.mul_le_mul_left (s^3) hs
  have large : 128*s^4-32*s^3+32*s^3 = 128*s^4 := Nat.sub_add_cancel (by nlinarith [Nat.zero_le (s^4)])
  have gain : 32*s^2-s+s = 32*s^2 := Nat.sub_add_cancel (by nlinarith)
  have thin : b^3 ≤ a^2 := by
    rw [left,right,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith
  have dense : 8 ≤ q^(32*s^2-s) :=
    (Nat.pow_le_pow_left hq 3).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have eq : M = q^s*L := by
    unfold M L
    rw [← mul_assoc,← pow_add,add_comm s,gain]
  have low : 8*a ≤ L := Nat.mul_le_mul_right _ dense
  have le : b ≤ a := by
    rw [left,right]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have middle : L ≤ M := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨eq,outside hq hs large left right gain,reverse ha thin (by omega),
    Prism.frozen hb ha (by omega) (by omega) (.inl (stronger hq hs large left right))⟩

end OnlineReachabilityPreservers.Nectar
