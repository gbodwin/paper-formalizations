import Directed.PolySparse
namespace Directed.Poly
open Finset
open scoped Classical

def frac (q : ℚ) := q - (⌊q⌋₊ : ℚ)
def bin (k : ℕ) (q : ℚ) := ⌊frac q * k⌋₊

theorem bin_lt {k : ℕ} (hk : 0 < k) {q : ℚ} (hq : 0 ≤ q) : bin k q < k := by
  have lo : 0 ≤ frac q := sub_nonneg.mpr (Nat.floor_le hq)
  have hi : frac q < 1 := by unfold frac; linarith [Nat.lt_floor_add_one q]
  have a : (0:ℚ) < k := by exact_mod_cast hk
  exact (Nat.floor_lt (mul_nonneg lo a.le)).mpr (by simpa using mul_lt_mul_of_pos_right hi a)

theorem near {k : ℕ} {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) (e : bin k p = bin k q) :
    |(frac p - frac q)*(k:ℚ)| ≤ 1 := by
  have a (x : ℚ) (h : 0 ≤ x) : 0 ≤ frac x * k :=
    mul_nonneg (sub_nonneg.mpr (Nat.floor_le h)) (by positivity)
  have b := Nat.floor_le (a p hp)
  have c := Nat.lt_floor_add_one (frac p*k)
  unfold bin at e
  rw [e] at b c
  rw [abs_le,sub_mul]
  constructor <;> linarith only [b,c,Nat.floor_le (a q hq),Nat.lt_floor_add_one (frac q*k)]

variable {J : Type} {S : Finset J} {x : J → ℚ} {k n : ℕ}

theorem collide (hk : 0 < k) (hs : S.card ≤ n)
    (hx : ∀ j, 0 ≤ x j) :
    ∃ p q : ℕ, p < q ∧ q ≤ k^n ∧
      ∀ j ∈ S, bin k (p*x j) = bin k (q*x j) := by
  classical
  let f (p : ℕ) (j : ↥S) : Fin k :=
    ⟨bin k (p*x j),bin_lt hk (mul_nonneg (by positivity) (hx j))⟩
  have h : (univ : Finset (↥S → Fin k)).card < (range (k^n+1)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_range]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right hk hs)
  obtain ⟨p,hp,q,hq,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h
    (f:=f) (fun _ _ => mem_univ _)
  rcases ne.lt_or_gt with lt|gt
  · exact ⟨p,q,lt,Nat.le_of_lt_succ (mem_range.mp hq),
      fun j hj => congrArg Fin.val (congrFun e ⟨j,hj⟩)⟩
  exact ⟨q,p,gt,Nat.le_of_lt_succ (mem_range.mp hp),
    fun j hj => congrArg Fin.val (congrFun e.symm ⟨j,hj⟩)⟩

theorem round_ray (hk : 0 < k) (hs : S.card ≤ n) (ne : S.Nonempty)
    (hx : ∀ j, 0 ≤ x j) (onS : On S x) (pos : ∃ j ∈ S, 0 < x j) :
    ∃ (z : J → ℕ) (t : ℚ), (∀ j, z j ≤ k^n) ∧ (∃ j, z j ≠ 0) ∧
      (∀ j, x j = 0 → z j = 0) ∧
      ∀ j ∈ S, |((z j:ℚ) - t*x j)*(k:ℚ)| ≤ 1 := by
  obtain ⟨a,ha,top⟩ := S.exists_max_image x ne
  obtain ⟨i,hi,u⟩ := pos
  have h := u.trans_le (top i hi)
  let y (j : J) := x j / x a
  have hy (j) : 0 ≤ y j := div_nonneg (hx j) h.le
  have le (j) : y j ≤ 1 := by
    apply (div_le_one h).mpr
    by_cases m : j ∈ S
    · exact top j m
    rw [onS j m]; exact h.le
  obtain ⟨p,q,lt,hq,e⟩ := collide hk hs hy
  let z (j : J) := ⌊q*y j⌋₊ - ⌊p*y j⌋₊
  refine ⟨z,((q:ℚ)-p)/x a,?_,⟨a,?_⟩,?_,?_⟩
  · intro j
    have m := Nat.floor_mono (mul_le_mul_of_nonneg_left (le j) (Nat.cast_nonneg (α:=ℚ) q))
    rw [mul_one,Nat.floor_natCast] at m
    exact (Nat.sub_le _ _).trans (m.trans hq)
  · simp [z,y,div_self h.ne',Nat.sub_ne_zero_of_lt lt]
  · intro j hj; simp [z,y,hj]
  intro j hj
  have a1 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (hy j)
  have a2 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (hy j)
  have m := Nat.floor_mono (mul_le_mul_of_nonneg_right (show (p:ℚ) ≤ q by exact_mod_cast lt.le) (hy j))
  have eq : (z j : ℚ) - ((q:ℚ)-p)/x a * x j = frac (p*y j) - frac (q*y j) := by
    unfold z frac
    rw [Nat.cast_sub m]
    unfold y
    ring
  rw [eq]
  exact near a1 a2 (e j hj)
end Directed.Poly
