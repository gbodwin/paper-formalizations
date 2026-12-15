import OnlineReachabilityPreservers.ZoneNectarLiteral

/-! A test regime with a growing gain while the smaller budget approaches the square-root exponent. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


variable {s : ℕ}

theorem growth (hq : 0 < q) (hs : 0 < s) (large : a = q^(6*s^3))
    (small : b = q^(3*s^3+3*s^2)) :
    Prism.Test b a (q^s*a) := by
  have bound : s^2 ≤ s^3 := Nat.pow_le_pow_right hs (by decide)
  apply scale (by rw [large]; positivity) hq (G := 6*s^2) (A := 6*s^3)
    (by positivity) (by omega) large.le
  · rw [large,small,← pow_add,← pow_mul]
    exact le_of_eq (by ring)
  rw [mul_pow,← pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right hq
  have p : s^5 ≤ s^7 := Nat.pow_le_pow_right hs (by decide)
  nlinarith

theorem fixed (ha : 0 < a) (ph : 0 < h) (low : 8*a ≤ M)
    (gap : b^2 ≤ q^G*a) (limit : q^(G*(h+1)) ≤ a) :
    ¬ Prism.Fits b a M h (h*h) (h+2) := by
  intro fit
  unfold Prism.Fits at fit
  let r := (h+1)^2+1
  rw [show h*h+(h+2)+h = r by unfold r;ring,
      show h+2+h = 2*(h+1) by ring,pow_mul b] at fit
  have cap : (b^2)^(h+1)*a^(h*h+h) ≤ a^r := by
    calc
      _ ≤ (q^G*a)^(h+1)*a^(h*h+h) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left gap _)
      _ = q^(G*(h+1))*a^(h+1)*a^(h*h+h) := by rw [mul_pow,pow_mul]
      _ ≤ a*a^(h+1)*a^(h*h+h) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ limit)
      _ = _ := by unfold r;ring
  have strict : (8*a)^r < (3*M)^r := Nat.pow_lt_pow_left (by omega) (by unfold r;omega)
  apply (not_lt_of_ge ((Nat.le_mul_of_pos_left _ (by positivity : 0 < (2*h)^h)).trans fit))
  rw [mul_assoc (8^r)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cap) (by rwa [← mul_pow])

theorem separation (hq : 0 < q) (large : a = q^(6*s^3))
    (small : b = q^(3*s^3+3*s^2)) (ph : 0 < h) (lt : h < s) (low : 8*a ≤ M) :
    ¬ Prism.Fits b a M h (h*h) (h+2) := by
  apply fixed (by rw [large];positivity) ph low (q := q) (G := 6*s^2)
  · rw [large,small,← pow_add,← pow_mul]
    exact le_of_eq (by ring)
  rw [large]
  apply Nat.pow_le_pow_right hq
  exact (Nat.mul_le_mul_left (6*s^2) (show h+1 ≤ s from lt)).trans_eq (by ring)

theorem gain (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M) (big : max n p ≤ M)
    (hq : 0 < q) (hs : 0 < s) (large : max n p = q^(6*s^3))
    (small : min n p = q^(3*s^3+3*s^2)) :
    q^s*max n p ≤ 8*M := by
  by_cases low : q^s ≤ 8
  · exact Nat.mul_le_mul low big
  have dense := Nat.mul_le_mul_right (max n p) (le_of_not_ge low)
  have test := growth hq hs large small
  have either : Prism.Test n p (q^s*max n p) ∨ Prism.Test p n (q^s*max n p) := by
    rcases le_total n p with le|le
    · rw [min_eq_left le] at test
      left
      rwa [max_eq_right le] at test ⊢
    rw [min_eq_right le] at test
    right
    rwa [max_eq_left le] at test ⊢
  obtain ⟨v,hv,t,ht,out,_,ss,free,lo,_⟩ := Prism.frozen hn hp (by omega) (by omega) either
  exact lo.trans (Nat.mul_le_mul_left _ (top.smaller hv ht out (fun i => (ss i).2) free))

end OnlineReachabilityPreservers.Nectar
