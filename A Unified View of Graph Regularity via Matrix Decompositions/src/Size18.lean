import Answer18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Learn
open GraphRegularity.Dynamic
variable {V : Type} [Fintype V]

theorem clog_bound (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2*(n+1) := by
  cases e : Nat.clog 2 n with
  | zero => simp; omega
  | succ h =>
    have t := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (show h < Nat.clog 2 n by omega)
    rw [pow_succ]
    omega

theorem growth {k : ℕ} (hk : 0 < k) (a h : ℕ) :
    (a * (h+1)) ^ k ≤ (a*k)^k * 2^h := by
  have hh : h+1 ≤ k * 2^(h/k) :=
    (Nat.lt_mul_div_succ h hk).trans_le (Nat.mul_le_mul_left k (Nat.lt_two_pow_self (n := h/k)))
  calc
    _ ≤ (a*(k*2^(h/k)))^k := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _
    _ = (a*k)^k * 2^(h/k*k) := by rw [← mul_assoc,mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self h k))

theorem states {t : Dynamic.Tree V} (hh : height t ≤ Nat.clog 2 (Fintype.card V))
    {k a D : ℕ} (hk : 0 < k) (hD : D+1 ≤ a * (height t+1)) :
    (D+1)^k ≤ (a*k)^k * (2*(Fintype.card V+1)) := by
  apply (Nat.pow_le_pow_left hD k).trans
  apply (growth hk a _).trans
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hh).trans (clog_bound _))

theorem bounded_states [Nonempty V] {r : ℕ} (hr : 0 < r) (d : V → ℝ) (C : Fin r → Cut V)
    (u : Dynamic.Tree V) :
    (candidates (resolution r (height (tree V))) u d C).card ≤
      (Fintype.card V+1) * ((2*r*(2*r))^(2*r) * (2*(Fintype.card V+1))) := by
  apply (candidates_size _ _ _ _).trans
  apply Nat.mul_le_mul_left
  apply states (t := tree V) (balanced (V := V)).choose_spec.2.2 (by omega)
  unfold resolution
  rw [Nat.mul_add,Nat.mul_one]
  omega

omit [Fintype V] in
theorem join_bound (X Y : Finset (Finset V)) : (join X Y).card ≤ X.card * Y.card := by
  exact card_image_le.trans_eq (card_product X Y)

end GraphRegularity.Learn
