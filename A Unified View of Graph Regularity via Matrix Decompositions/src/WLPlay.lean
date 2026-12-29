import WLCore
namespace GraphRegularity.Machine.WL
open Cost Expr
variable {n b j k : ℕ} {p x : DistQ n} {P : ℚ}

def mixE (j : ℕ) (p : DistQ n) (i : Fin n) :=
  binary .plus (binary .mul (.lit j) (.lit (p i))) (flat n)
def scaledE (P : ℚ) (j : ℕ) (p : DistQ n) (i : Fin n) :=
  binary .mul (.lit P) (mixE j p i)

theorem mix_small (hn : n ≤ b) (hj : j ≤ b) (hp : Sized b p) (i) :
    Small b (mixE j p i) := ⟨⟨natBit hj,hp i⟩,(flat_ok hn).1⟩

theorem scale_ok (hn : n ≤ b) (hj : j ≤ b) (hp : Sized b p)
    (hP : Bits b (P:ℝ)) (i) : Valid b 4 (scaledE P j p i) :=
  ⟨⟨hP,mix_small hn hj hp i⟩,le_rfl⟩

def scaleWord (hn : n ≤ b) (hj : j ≤ b) (hp : Sized b p) (hP : Bits b (P:ℝ)) :
    Bill (scaledQ P j p) (n*price b 4) :=
  tab (f := scaledQ P j p) fun i => runE _ (scale_ok hn hj hp hP i)

def blendWord (hn : n ≤ b) (hj : j ≤ b) (hp : Sized b p) :
    Bill (blendQ p j) (n*price b 5) :=
  tab (f := blendQ p j) fun i =>
    runE (binary .div (mixE j p i) (binary .plus (.lit j) (.lit 1)))
      ⟨⟨mix_small hn hj hp i,natBit hj,oneBit⟩,le_rfl⟩

def playBits (n k : ℕ) := k+n*(k+1)+n
theorem play_bits (hx : Sized k x) : Sized (playBits n k) (playQ x) := by
  intro i
  unfold playQ playBits
  split
  · rw [Rat.cast_div,Rat.cast_sum]
    have h := Bits.sum hx
    rw [Fintype.card_fin] at h
    exact ((hx i).div h).mono (Nat.le_add_right _ n)
  · rw [uniform,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact ((Bits.one (b := 0)).div (Bits.nat (le_refl n))).mono (by omega)

theorem scale_bits (hn : n ≤ b) (hj : j ≤ b) (hp : Sized b p) (hP : Bits b (P:ℝ)) :
    Sized (Expr.width 4 b) (scaledQ P j p) := by
  intro i
  have v := scale_ok hn hj hp hP i
  exact Expr.valBits v.1

def expE (p a : DistQ n) :=
  collect fun i => binary .mul (.lit (p i)) (.lit (a i))

theorem exp_ok {a : DistQ n} (hp : Sized b p) (ha : Sized b a) :
    Valid b (n*2) (expE p a) :=
  collectBudget (k := 1) _ (fun i => ⟨⟨hp i,ha i⟩,le_rfl⟩)

def stepCost (n b : ℕ) := rounding b (n*2) + n*4

/-- On integer-valued nonnegative scores use truncated natural subtraction
directly. Two sign/magnitude extractions, an addition and a subtraction. -/
def stepWord {a : DistQ n} {t : ℕ} (hx : Scores k x) (hp : Sized b p)
    (ha : Scores t a) (ht : t ≤ b) : Bill (stepQ x p a) (stepCost n b) := by
  let c := ceilE _ (exp_ok hp (ha.bits ht))
  let d := distArray fun i => ((x i).num.toNat + (a i).num.toNat - c.out : ℕ)
  refine ⟨view d,c.ticks+n*4,?_,Nat.add_le_add_right c.within _⟩
  have e : c.out = ⌈∑ i, p i * a i⌉₊ := by rw [c.exactOut,expE,collected]; rfl
  funext i
  obtain ⟨r,_,er⟩ := hx i
  obtain ⟨s,_,es⟩ := ha i
  dsimp only [d,stepQ]
  rw [view_eq,e,er,es,← add_sub_assoc]
  simp only [Rat.num_natCast,Int.toNat_natCast]
  rcases le_total ⌈∑ i, p i * a i⌉₊ (r+s) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast h)

theorem step_scores {a : DistQ n} {t : ℕ} (hx : Scores k x) (ha : Scores t a) :
    Scores (k+t) (stepQ x p a) := by
  intro i
  obtain ⟨r,hr,er⟩ := hx i
  obtain ⟨s,hs,es⟩ := ha i
  let c := ⌈∑ i, p i * a i⌉₊
  refine ⟨r+s-c,by omega,?_⟩
  simp only [stepQ]
  rw [er,es,← add_sub_assoc]
  change max 0 ((r:ℚ) + s - c) = _
  rcases le_total c (r+s) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast h)

end GraphRegularity.Machine.WL
