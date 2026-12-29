import Weak.Produce
namespace Directed.LDD
open Finset Height
variable {E : Type} [Fintype E] [DecidableEq E] {b : E → ℚ}
  {m d k N : ℕ} {x : ℚ}

theorem smallPow (h : Small k x) (j : ℕ) : Small (j*k) (x^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one _
  | succ j ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

omit [Fintype E] in
theorem hits_length (e : E) (xs : List (Finset E)) : hits e xs ≤ xs.length := by
  induction xs with
  | nil => simp [hits]
  | cons X xs ih => simp only [hits,List.length_cons]; split <;> omega

def width (M N m d : ℕ) := max (M*(m+1)+3) (N*(m+d+1))

theorem numbers (h : ∀ e, Small m (b e)) (p : Small d (2*N)) (xs : List (Finset E))
    (l : xs.length ≤ N) (e : E) :
    Small (width (Fintype.card E) N m d) (cost b N xs e) := by
  have s := small_sum univ b (fun i _ => h i)
  rw [card_univ] at s
  unfold cost
  split
  · have u : Small 1 2 := by unfold Small; decide
    exact ((one 0).add (u.mul s)).mono (by unfold width; omega)
  have f := (one 0).add ((one 0).div (p.mul (h e)))
  apply (smallPow f (hits e xs)).mono
  apply le_trans _ (le_max_right ..)
  rw [show 0+(0+(d+m))+1 = m+d+1 by omega]
  exact Nat.mul_le_mul_right _ ((hits_length _ _).trans l)

theorem questions (h : ∀ e, Small m (b e)) (p : Small d (2*N))
    (pick : (E → ℚ) → Finset E) (hk : k < N) (e : E) :
    Small (width (Fintype.card E) N m d) (cost b N (series b N pick k) e) := by
  have l (j) : (series b N pick j).length = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [series,ih]
  exact numbers h p _ ((l k).le.trans hk.le) e

omit [DecidableEq E] [Fintype E] in
theorem budget_width {w : E → ℚ} {r s : ℚ} {n : ℕ}
    (h : ∀ e, Small m (w e)) (hr : Small d r) (hs : Small d s) (e : E) :
    Small (m+d+193*depth n+2) (budget n r s w e) := by
  have u : Small 1 2 := by unfold Small; decide
  have j : Small (m+1) (trim n s w e) := by
    unfold trim
    split
    · simpa only [Nat.add_comm 1] using u.mul (h e)
    exact zero _
  have a : Small (1+d) (min r (2*s)) := by
    rcases le_total r (2*s) with q|q
    · rw [min_eq_left q]; exact hr.mono (by omega)
    rw [min_eq_right q]; exact u.mul hs
  have y := smallPow u (193*depth n)
  exact (j.mul (y.mul a)).mono (by omega)

omit [DecidableEq E] in
theorem log_bound {w : E → ℚ} {r s : ℚ} {n : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hr : 1 ≤ r) (hs : 0 ≤ s) {D R W : ℕ} (hn : (n:ℚ)+1 ≤ 2^D)
    (u : r ≤ 2^R) (v : ∑ i, w i ≤ 2^W) :
    levels (n+1) (budget n r s w) ≤ 5+D+193*depth n+R+W := by
  have est : ∑ i, budget n r s w i ≤ 4 * (∑ i, w i) * factor n r s := by
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun i _ => (budgets hw hr hs n i).2.2
  have f : factor n r s ≤ (2:ℚ)^(193*depth n) * 2^R :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans u) (zero_le_one.trans (slack_one n))
  let t := 4+D+193*depth n+R+W
  have big : 4*((↑(n+1)):ℚ)*(∑ i, budget n r s w i) ≤ 2^t := by
    push_cast
    apply (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ 4*((n:ℚ)+1))).trans
    have z := sum_nonneg (s:=univ) fun i _ => hw i
    apply le_trans (b:=4*(2:ℚ)^D*(4*2^W*((2:ℚ)^(193*depth n)*2^R)))
    · have := factor_nn n hr hs
      gcongr
    unfold t
    simp only [pow_add]
    ring_nf
    exact le_rfl
  have bnd : ⌈4*((↑(n+1)):ℚ)*(∑ i, budget n r s w i)⌉₊ ≤ 2^t :=
    Nat.ceil_le.mpr (by exact_mod_cast big)
  have log {j : ℕ} (a : j ≤ 2^t) : j.log2 ≤ t := by
    by_cases e : j = 0
    · simp [e]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le e).trans a)
  have := log bnd
  unfold t at this
  unfold levels
  omega
end Directed.LDD
