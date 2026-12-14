import OnlineReachabilityPreservers.StripScale

/-! Count successful path intervals at a fixed vertex scale.
The last available path budget itself supplies the lower bound. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Strip
open Finset
open scoped Classical
variable {k n m a j : ℕ}

theorem account (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 2^m ≤ n)
    (upper : n ≤ 2^(m+1)) (cap : a ≤ 2*m) (large : m ≤ 2*a+1) (l : ℕ) (room : 16*2^(a+l) ≤ n^2)
    (rows : Fin (2^(a+l)) → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible true k rows) :
    (∑ i, (rows i).length)^96 * 2^(95*(scales k n a).card) ≤
      2^(512+64*(m+a)+l+95*(scales k n (a+l)).card) := by
  induction l with
  | zero =>
    apply (Nat.mul_le_mul_right _ (begin_bound lo upper (by omega) (by omega) rows ss ok)).trans
    rw [← pow_add,add_zero a]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ l ih =>
    have pn := (by positivity : 0 < 2^m).trans_le hn
    obtain ⟨prev,nd,free,top,_,_⟩ := localOrderExtremal_isDense n (2^(a+l)) k true pn (by positivity)
    have de : 2^(a+(l+1)) = 2*2^(a+l) := pow_succ' _ _
    have before := ih (by omega) prev nd free
    by_cases hit : Box k n (2^(a+(l+1)))
    · have high := scaled_rectangle_mass_bound (by decide : 0 < 1) (by decide : 0 < 2)
        top (by simp) de.le rows ss ok
      rw [mul_one] at high
      apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high 96)).trans
      rw [mul_pow,mul_assoc]
      apply (Nat.mul_le_mul_left _ before).trans
      rw [← pow_add]
      have more := mark (j:=a+l) hit
      apply Nat.pow_le_pow_right (by decide)
      rw [← add_assoc a l 1]
      omega
    have mono : (scales k n (a+l)).card ≤ (scales k n (a+(l+1))).card :=
      card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have low := slow lo hi pn (by positivity) room de.le hit top rows ss ok
    apply (Nat.mul_le_mul_right _ (flat low)).trans
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left _ before).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For any admissible endpoint j, the dyadic path budgets below
it include many whole rectangles with the same vertex range. -/
theorem count (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 2^m ≤ n)
    (upper : n ≤ 2^(m+1)) (fit : j+4 ≤ 2*m) :
    285*j ≤ 1600+128*m+285*(scales k n j).card := by
  have room : 16*2^j ≤ n^2 := by
    apply le_trans _ (Nat.pow_le_pow_left hn 2)
    rw [show (16:ℕ)=2^4 by decide,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let a := 2*m/3
  by_cases small : j ≤ a
  · rw [initial lo hi hn (by unfold a at small; omega) room]
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  obtain ⟨rows,ss,ok,_,_,long⟩ := localOrderExtremal_isDense n (2^(a+l)) k true
    ((by positivity : 0 < 2^m).trans_le hn) (by positivity)
  have high := account lo hi hn upper (by unfold a; omega) (by unfold a; omega) l room rows ss ok
  have c := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left long 96)).trans high
  rw [← pow_mul,← pow_add] at c
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c
  rw [initial lo hi hn (by unfold a;omega) ((Nat.mul_le_mul_left 16
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a l))).trans room)] at this
  unfold a at *
  omega

theorem frequency (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 2^m ≤ n)
    (upper : n ≤ 2^(m+1)) :
    442*m ≤ 2740+285*(scales k n (2*m-4)).card := by
  by_cases small : m < 2
  · omega
  have := count lo hi hn upper (show 2*m-4+4 ≤ 2*m by omega)
  omega

/-- More than 77 percent of exponents from zero through 2m−4
succeed for every n in the indicated vertex scale. -/
theorem density (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 2^m ≤ n)
    (upper : n ≤ 2^(m+1)) (large : 1000 ≤ m) :
    77*(2*m-4+1) < 100*(scales k n (2*m-4)).card := by
  have := frequency lo hi hn upper
  omega

end OnlineReachabilityPreservers.Strip
