import WLPlay
namespace GraphRegularity.Machine.WL
open Cost Expr Finset
variable {n b j : ℕ} {v : VecQ n}

def squareE (v : VecQ n) (i : Fin n) :=
  let a := Expr.lit (v (true,i))
  let c := Expr.lit (v (false,i))
  binary .plus (.binary .mul a a) (.binary .mul c c)

theorem square_ok (hv : Sized b v) (i) : Valid b 3 (squareE v i) :=
  ⟨⟨⟨hv _,hv _⟩,hv _,hv _⟩,le_rfl⟩

def rewardE (j : ℕ) (v : VecQ n) (i : Fin n) :=
  binary .mul (.lit (4*n*j:ℕ)) (.binary .div (squareE v i) (collect (squareE v)))

def payoutOps (n : ℕ) := 3 + n*4 + 1 + 1

theorem reward_ok (hj : 4*n*j ≤ b) (hv : Sized b v) (i) :
    Valid b (payoutOps n) (rewardE j v i) := by
  have g := collectBudget (b := b) (k := 3) (squareE v) (square_ok hv)
  refine ⟨⟨natBit hj,(square_ok hv i).1,g.1⟩,?_⟩
  simp only [rewardE,ops,zero_add,payoutOps]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (square_ok hv i).2 g.2) _) _

theorem reward_eq (j : ℕ) (v : VecQ n) (i : Fin n) :
    (⌊(rewardE j v i).value⌋₊:ℚ) = payout j v i := by
  simp only [rewardE,payout,Expr.value,eval,collected,squareE,sq]

def payoutCost (n b : ℕ) := n * rounding b (payoutOps n)

def payWord (hj : 4*n*j ≤ b) (hv : Sized b v) :
    Bill (payout j v) (payoutCost n b) :=
  tab (f := payout j v) (k := rounding b (payoutOps n)) fun i => by
    let g := floorE _ (reward_ok hj hv i)
    exact ⟨g.out,g.ticks,g.exactOut.trans (reward_eq _ _ _),g.within⟩

/-- Any witness, even zero and irrespective of tie order, gives integer
rewards bounded by 4*n*j. -/
theorem pay_scores (v : VecQ n) (j : ℕ) : Scores (4*n*j) (payout j v) := by
  let a := fun i => v (true,i)^2 + v (false,i)^2
  have pos (i) : 0 ≤ a i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let m := ∑ i, a i
  intro i
  refine ⟨⌊(4*n*j:ℕ)*(a i/m)⌋₊,?_,rfl⟩
  have le : a i ≤ m := single_le_sum (f := a) (fun k _ => pos k) (mem_univ i)
  have g : a i/m ≤ 1 := by
    rcases (le_trans (pos i) le).eq_or_lt with h | h
    · rw [← h,div_zero]; exact zero_le_one
    · exact (div_le_iff₀ h).mpr (by rwa [one_mul])
  have q := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg (4*n*j)) (div_nonneg (pos i)
    ((pos i).trans le)))).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) g)
  exact_mod_cast q

end GraphRegularity.Machine.WL
