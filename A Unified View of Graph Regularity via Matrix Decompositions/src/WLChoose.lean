import WLTrain
namespace GraphRegularity.Machine
open Cost WL
variable {n b : ℕ} {l : Axes n} {P : ℚ} {M : MatrixQ n}

def maxScore (n j : ℕ) := innerBudget n j * (4*n*j)
def learnBits (n j : ℕ) := n+j+4*n*j+playBits n (maxScore n j)
def chooseBits (n j : ℕ) := Expr.width 5 (learnBits n j)

theorem learn_budget (n j b : ℕ) : Budget n j (maxScore n j) (learnBits n j + b) := by
  unfold learnBits; constructor <;> omega

theorem choose_flat (n j : ℕ) : Sized (chooseBits n j) (uniform n) := by
  intro i
  rw [uniform,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact ((Bits.one (b := 0)).div (Bits.nat (le_refl n))).mono (by
    unfold chooseBits Expr.width learnBits; omega)

theorem trained_sized (l : Axes n) (M : MatrixQ n) (P : ℚ) (j : ℕ) (r s : ℕ)
    (x : DistQ n) (hx : Scores s x) (h : s+r*(4*n*j) ≤ maxScore n j) :
    Sized (chooseBits n j) ((train l M P j r x).1.getD (uniform n)) := by
  induction r generalizing s x with
  | zero => exact choose_flat _ _
  | succ r ih =>
    have c : Budget n j (maxScore n j) (learnBits n j) := by
      simpa using learn_budget n j 0
    have hp := (play_bits (hx.bits le_rfl)).mono (after c h)
    rw [train,playView]
    split
    · intro i
      let t := Expr.binary .div (mixE j (playQ x) i) (Expr.binary .plus (.lit j) (.lit 1))
      have v : Expr.Small (learnBits n j) t := ⟨mix_small c.hn c.hj hp i,natBit c.hj,oneBit⟩
      exact Expr.valBits v
    · rename_i v _
      simp only [stepView,payView]
      exact ih (s+4*n*j) _ (step_scores hx (pay_scores v j)) (by rw [Nat.succ_mul] at h; omega)

theorem choose_sized (l : Axes n) (M : MatrixQ n) (P : ℚ) (j : ℕ) :
    Sized (chooseBits n j) (chooseQ l M P j).1 := by
  rw [chooseQ]
  split
  · exact choose_flat n j
  · exact trained_sized l M P j _ 0 0 (fun _ => ⟨0,le_rfl,by simp⟩) (by rw [zero_add]; exact le_rfl)

def wordChooseCost (n j b : ℕ) :=
  let c := learnBits n j + b
  n*WL.price c 1 + 1 + innerBudget n j * roundTime n c

/-- Uniform and zero-price branches use the same word division. The
precomputed uniform vector is also available as the fallback on timeout. -/
def wordChoose (j : ℕ) (hl : l.Nodup) (hm : Sized b M) (hP : Bits b (P:ℝ)) :
    Bill (chooseQ l M P j).1 (wordChooseCost n j b) := by
  let c := learn_budget n j b
  let f := WL.unif c.hn
  exact if zero : P.num = 0 then by
    exact ⟨f.out,f.ticks + 1,by rw [chooseQ,ite_eq_left (Rat.num_eq_zero.mp zero),f.exactOut],
      (Nat.add_le_add_right f.within _).trans (Nat.le_add_right _ _)⟩
  else by
    let a := trainWord hl (hm.mono (Nat.le_add_left _ _)) (hP.mono (Nat.le_add_left _ _)) c
      (innerBudget n j) 0 0 (fun _ => ⟨0,le_rfl,by simp⟩) (by rw [zero_add]; exact le_rfl)
    exact ⟨a.out.getD f.out,f.ticks + 1 + a.ticks,by
      rw [chooseQ,ite_eq_right (mt Rat.num_eq_zero.mpr zero),a.exactOut,f.exactOut],
      Nat.add_le_add (Nat.add_le_add_right f.within _) a.within⟩

theorem wordChoose_spec (j : ℕ) (hl : l.Nodup) (hm : Sized b M) (hP : Bits b (P:ℝ)) :
    let t := wordChoose j hl hm hP
    t.out = (chooseQ l M P j).1 ∧ t.ticks ≤ wordChooseCost n j b ∧ Sized (chooseBits n j) t.out := by
  intro t
  exact ⟨t.exactOut,t.within,by rw [t.exactOut]; exact choose_sized _ _ _ _⟩

theorem word_order (j : ℕ) (hm : Sized b M) (hP : Bits b (P:ℝ)) :
    let t := wordChoose j ord_nodup hm hP
    t.out = (chooseQ (order n) M P j).1 ∧ t.ticks ≤ wordChooseCost n j b ∧
      Sized (chooseBits n j) t.out := wordChoose_spec j ord_nodup hm hP

end GraphRegularity.Machine
