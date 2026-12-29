import VFTEmulators.PolicyTightRecord
namespace VFTEmulators.Policy.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (w : Coins V 2)
local notation "N" => Fintype.card V

/-- Distinct bonus edges including successful samples duplicating a spanner edge. -/
def bonusEdges := (X.S f w).biUnion fun e =>
  pairs 2 (toss w) ((X.pre f w e).1 ++ [e]) (orientation e).1 (orientation e).2
    (X.fault f w e)

theorem bonuses :
    (X.bonusEdges f w).card ≤ (X.S f w).card + (Bet.hits (X.trials f) w).card := by
  have sub : X.bonusEdges f w ⊆ X.bound f w := by
    intro a ha
    obtain ⟨e,h,m⟩ := mem_biUnion.mp ha
    exact X.extra f w h m
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem sharp (hf : 0 < f) (ok : w ∉ X.exceptions f d) :
    mu (X.S f w) X.rank (X.fault f w) ≤
      d^2*(16*((X.S f w).card/128) + 2*L N) + N^2*(5*f*wide N^3) := by
  obtain ⟨b,miss,cover⟩ := X.compactRecord f w hf
  rw [← X.total]
  apply (X.residual f w b cover).trans
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (slackPaths_le f N hf))
  apply le_of_not_gt
  intro high
  rw [two_mul] at high
  apply ok
  have le := (Nat.div_le_self (X.S f w).card 128).trans (Dual.graph_order _)
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le le),
    mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,high.le,miss⟩⟩⟩

def excess (n : ℕ) := 16*L n + 10*wide n^3

theorem path_estimate {n m b u i l q : ℕ} (hi : 128*i ≤ m) (s : ℝ) (hf : 0 < f) (_hs : 1 ≤ s)
    (small : s ≤ (n:ℝ)) (bs : (b:ℝ) ≤ 2*s)
    (a : u ≤ b^2*(16*i+2*l) + n^2*(5*f*q^3)) :
    2*(u:ℝ) ≤ s^2*m + (n:ℝ)^2*f*(16*(l:ℝ) + 10*(q:ℝ)^3) := by
  have le : 128*(i:ℝ) ≤ m := by
    exact_mod_cast hi
  have b2 : (b:ℝ)^2 ≤ (2*s)^2 := pow_le_pow_left₀ (Nat.cast_nonneg b) bs _
  have b3 : (b:ℝ)^2 ≤ (2*(n:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg b) (bs.trans (mul_le_mul_of_nonneg_left small (by norm_num))) _
  have cast : (u:ℝ) ≤ (b:ℝ)^2*(16*(i:ℝ)+2*l) + (n:ℝ)^2*(5*f*(q:ℝ)^3) := by
    exact_mod_cast a
  have ff : (1:ℝ) ≤ f := by exact_mod_cast hf

  linarith only [cast,mul_le_mul_of_nonneg_left le (sq_nonneg s),
    mul_le_mul_of_nonneg_right b2 (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_right b3 (Nat.cast_nonneg (α := ℝ) (l)),
    mul_le_mul_of_nonneg_left ff (by positivity : 0 ≤ (n:ℝ)^2*l)]

theorem bonus_estimate {n m b u : ℕ} (s : ℝ) (hn : 0 < n) (hs : 1 ≤ s)
    (cubeEq : s^3 = (n:ℝ)*f) (bs : (b:ℝ) ≤ 2*s)
    (a : u ≤ m + 8*(16*m + n*b*overhead n + L n)) :
    (u:ℝ) ≤ 129*m + 24*((n:ℝ)^2*f/s^2)*overhead n := by
  have pos : 0 < s := zero_lt_one.trans_le hs
  have eq : (n:ℝ)^2*f/s^2 = n*s := by
    rw [div_eq_iff (by positivity)]
    rw [show (n:ℝ)^2*f = n*((n:ℝ)*f) by ring,← cubeEq];ring
  rw [eq]
  have ll : (L n:ℝ) ≤ overhead n := by exact_mod_cast (show L n ≤ overhead n by unfold overhead;omega)
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have small := ll.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le one hs))
  have u0 : (u:ℝ) ≤ m + 8*(16*(m:ℝ) + n*(b:ℝ)*overhead n + L n) := by exact_mod_cast a
  linarith only [u0,small,mul_le_mul_of_nonneg_left bs (by positivity : 0 ≤ (n:ℝ)*overhead n)]

end
end VFTEmulators.Policy.Input
