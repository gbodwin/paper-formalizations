import OrbitPlay
import RoundTable
namespace GraphRegularity.Gate.LearnRun
open Machine Addr Cost
variable {n b j : ℕ} {x p a : DistQ n} {v : VecQ n}
def raw (x p a : DistQ n) (i : Fin n) :=
  Expr.binary .minus (.binary .plus (.lit (x i)) (.lit (a i))) (WL.expE p a)
theorem raw_ok (hx : WL.Sized b x) (hp : WL.Sized b p) (ha : WL.Sized b a) (i : Fin n) :
    WL.Valid b (adjOps n) (raw x p a i) := by
  have t := WL.exp_ok hp ha
  refine ⟨⟨⟨hx i,ha i⟩,t.1⟩,?_⟩
  have h := t.2
  simp only [raw,Expr.ops,adjOps,pairOps]
  omega
theorem clip (m : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    (⌊(m:ℚ)-q⌋₊:ℚ) = max 0 ((m:ℚ)-⌈q⌉₊) := by
  by_cases h : ⌈q⌉₊ ≤ m
  · have he : ⌊(m:ℚ)-q⌋₊ = m-⌈q⌉₊ := by
      suffices z : ∀ k : ℕ, k ≤ ⌊(m:ℚ)-q⌋₊ ↔ k ≤ m-⌈q⌉₊ from
        le_antisymm ((z _).mp le_rfl) ((z _).mpr le_rfl)
      intro k
      rw [Nat.le_floor_iff (sub_nonneg.mpr (Nat.ceil_le.mp h)),Nat.le_sub_iff_add_le h,add_comm]
      by_cases u : k ≤ m
      · rw [← Nat.le_sub_iff_add_le u,Nat.ceil_le,Nat.cast_sub u]
        constructor <;> intro <;> linarith
      · have v : (m:ℚ) < k := by exact_mod_cast (lt_of_not_ge u)
        constructor
        · intro;linarith
        · intro;omega
    rw [he,Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · have t : (m:ℚ) < q := lt_of_not_ge (mt Nat.ceil_le.mpr h)
    rw [Nat.floor_of_nonpos (sub_nonpos.mpr t.le),Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast (lt_of_not_ge h).le))]
theorem raw_eq {k r : ℕ} (hx : WL.Scores k x) (hp : ∀ i, 0 ≤ p i) (ha : WL.Scores r a) (i) :
    Round.clipped (raw x p a i).value = stepQ x p a i := by
  obtain ⟨u,_,hu⟩ := hx i
  obtain ⟨t,_,ht⟩ := ha i
  have h : 0 ≤ ∑ l, p l * a l := Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (by
    obtain ⟨f,_,e⟩ := ha l
    rw [e];positivity)
  have z := clip (u+t) _ h
  rw [Nat.cast_add] at z
  simp only [Round.clipped,stepQ,raw,WL.expE,Expr.value,eval,collected,hu,ht,← add_sub_assoc]
  exact z

def bound (n j : ℕ) :=
  let a := Expr.binary .plus (.lit 1) (.lit 1)
  Expr.binary .mul (.binary .mul (.binary .plus a a) (.lit n)) (.lit j)
def reward (j : ℕ) (v : VecQ n) (i : Fin n) :=
  Expr.binary .mul (bound n j) (.binary .div (WL.squareE v i) (collect (WL.squareE v)))
theorem pay_ok (hn : n ≤ b) (hj : j ≤ b) (hv : WL.Sized b v) (i : Fin n) :
    WL.Valid b (adjOps n) (reward j v i) := by
  have t := collectBudget (b:=b) (k:=3) (WL.squareE v) (WL.square_ok hv)
  have h : Expr.Small b (bound n j) :=
    ⟨⟨⟨⟨WL.oneBit,WL.oneBit⟩,WL.oneBit,WL.oneBit⟩,WL.natBit hn⟩,WL.natBit hj⟩
  refine ⟨⟨h,(WL.square_ok hv i).1,t.1⟩,?_⟩
  have u := t.2
  have z := (WL.square_ok hv i).2
  simp only [reward,bound,Expr.ops,adjOps,pairOps]
  omega
theorem pay_eq (j : ℕ) (v : VecQ n) (i : Fin n) :
    Round.clipped (reward j v i).value = payout j v i := by
  rw [← WL.reward_eq]
  simp only [Round.clipped,reward,WL.rewardE,Expr.value,eval,bound,Nat.cast_mul,Nat.cast_ofNat]
  norm_num
end GraphRegularity.Gate.LearnRun
