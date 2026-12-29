import Spanning.LevelReal

namespace Spanning.Levels
open Finset
variable {A : Type} [DecidableEq A] {n B : ℕ}

theorem extend_trials {f s d j m : ℕ} (p : 0 < d) (h : f ≤ d*s) (le : d*j ≤ m) :
    2^j * f^m ≤ (f+s)^m := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (amplify_misses p h j) (Nat.pow_le_pow_left (Nat.le_add_right ..) _)

theorem long_draw {E S : Finset A} (sub : S ⊆ E) (live : S.Nonempty)
    {d j m : ℕ} (pos : 0 < d) (bound : (E \ S).card ≤ d*S.card) (le : d*j ≤ m) :
    2^j * ((draw E m).filter fun T => Disjoint T S).card ≤ (draw E m).card := by
  have eq : ((draw E m).filter fun T => Disjoint T S) =
      (E \ S).powersetCard (min m E.card) := by
    ext T
    simp only [draw,mem_filter,mem_powersetCard,subset_sdiff,and_assoc,and_comm]
  rw [eq,draw,card_powersetCard,card_powersetCard]
  have card := card_sdiff_add_card_eq_card sub
  have spos := card_pos.mpr live
  rcases le_total m E.card with a|a
  · rw [min_eq_left a]
    have b := extend_trials pos bound le
    rw [card] at b
    have p : 0 < E.card := by omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m) p)
    calc
      _ = 2^j * ((E \ S).card.choose m * E.card^m) := by ring
      _ ≤ 2^j * (E.card.choose m * (E \ S).card^m) :=
        Nat.mul_le_mul_left _ (choose_power (by omega) _)
      _ = E.card.choose m * (2^j * (E \ S).card^m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ b
  · rw [min_eq_right a,Nat.choose_eq_zero_of_lt (show (E \ S).card < E.card by omega)]
    simp

theorem block_upper (I : Input n) (v : Vertex n) (le : B ≤ I.degree v) :
    blocks I B v * B ≤ 2*I.degree v := by
  have u := Nat.div_mul_le_self (I.degree v - 1) B
  rw [blocks,Nat.succ_mul]
  omega

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {ρ : K}

def amount (I : Input n) (ρ : K) (j : ℕ) (v : Vertex n) :=
  ⌈(2*I.degree v*j : K)/ρ⌉₊

theorem amount_lower (I : Input n) (hp : 1 ≤ ρ) (j : ℕ) (v : Vertex n)
    (le : ⌈ρ⌉₊ ≤ I.degree v) : blocks I ⌈ρ⌉₊ v*j ≤ amount I ρ j v := by
  have a : ((blocks I ⌈ρ⌉₊ v):K)*⌈ρ⌉₊ ≤ 2*I.degree v := by exact_mod_cast block_upper I v le
  have b := (mul_le_mul_of_nonneg_left (Nat.le_ceil ρ)
    (Nat.cast_nonneg (α := K) (blocks I ⌈ρ⌉₊ v))).trans a
  apply Nat.cast_le (α := K) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ (zero_lt_one.trans_le hp),Nat.cast_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)

end Spanning.Levels
