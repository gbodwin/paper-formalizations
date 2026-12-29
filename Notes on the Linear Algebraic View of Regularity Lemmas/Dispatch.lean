import Parent

/-! Lower bound for the first request of the existing search implementation.
This is specific to its ordered list of tuples, with repetitions. -/
namespace AuthorReview
open Balanced Certified Notes Sketch

theorem fallback {n : ℕ} (E : EdgeList n) {e : ℚ} (he : 0 < e)
    (hd : tolerance e < 1) (hk : scale e ^ 2 < (keys E).card) :
    parent E e = searched E e ∧
    10 ≤ n ∧ 9 ≤ demand (scale e) 0 ∧
    2^180 ≤ (tuples n n (demand (scale e) 0)).length := by
  have hp : 0 < tolerance e := by unfold tolerance; positivity
  have h : 1 ≤ ⌊1 / (tolerance e)^2⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_one,one_le_div (by positivity)]
    nlinarith
  have hm : 3 ≤ scale e := Nat.add_le_add_right h 2
  have hb : 9 ≤ scale e ^ 2 := Nat.pow_le_pow_left hm 2
  have hc : (keys E).card ≤ n := by
    simpa [V,keys] using Finset.card_image_le (s := (Finset.univ : Finset (V n))) (f := neighbors E)
  have hn : 10 ≤ n := by omega
  have hb' : 9 ≤ demand (scale e) 0 := by simpa [demand] using hb
  refine ⟨by simp [parent,not_le.mpr hd,not_le.mpr hk],hn,hb',?_⟩
  rw [count,price,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (show 180 ≤ (n+n)*demand (scale e) 0 from
    Nat.mul_le_mul (show 20 ≤ n+n by omega) hb')

theorem attained_price : price 10 10 9 = 2^180 := by decide

end AuthorReview
