import TrialHeader
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
def budget (n b j : ℕ) := WL.tailWidth n b + WL.certWidth n b + Expr.width 7 b +
  chooseBits n j + b + j
def level (n b j : ℕ) := Pass.capacity n (learnBits n j+budget n b j)
def width (n b j : ℕ) := precision n (level n b j)
variable {n b j : ℕ} {A F : MatrixQ n} {z : DistQ n}
theorem reserve (n b j : ℕ) : budget n b j ≤ level n b j :=
  (Nat.le_add_left _ _).trans (Pass.reserve _ _)
theorem large (n b j : ℕ) : b ≤ level n b j :=
  le_trans (by unfold budget;omega) (reserve n b j)
theorem largeJ (n b j : ℕ) : j ≤ level n b j :=
  le_trans (by unfold budget;omega) (reserve n b j)
theorem largeY (n b j : ℕ) : chooseBits n j ≤ level n b j :=
  le_trans (by unfold budget;omega) (reserve n b j)
theorem hadSized (ha : WL.Sized b A) (hf : WL.Sized b F) : WL.Sized (b+b) (hadQ A F) := by
  intro p
  rw [hadQ,Rat.cast_mul]
  exact (ha p).mul (hf p)
theorem smallM (ha : WL.Sized b A) (hf : WL.Sized b F) (j : ℕ) :
    WL.Sized (budget n b j) (hadQ A F) :=
  (hadSized ha hf).mono (by unfold budget WL.certWidth;omega)
theorem smallP (ha : WL.Sized b A) (hf : WL.Sized b F) (C : Cut (Fin n)) (j : ℕ) :
    Bits (budget n b j) ((|read (hadQ A F) C|:ℚ):ℝ) := by
  rw [Rat.cast_abs]
  exact (WL.read_bits (hadSized ha hf) _).abs.mono (by unfold budget WL.certWidth;omega)
theorem smallR (hn : n ≤ b) (ha : WL.Sized b A) (hz : WL.Sized b z)
    (hf : WL.Sized b F) (j : ℕ) :
    WL.Sized (level n b j) (resid A z F) :=
  (WL.sub_bits hn ha hz hf).mono (le_trans (by unfold budget;omega) (reserve n b j))
theorem smallV (hn : n ≤ b) (ha : WL.Sized b A) (hz : WL.Sized b z)
    (hf : WL.Sized b F) (C : Cut (Fin n)) (j : ℕ) :
    Bits (level n b j) ((|read (resid A z F) C|:ℚ):ℝ) := by
  rw [Rat.cast_abs]
  exact (WL.read_bits (WL.sub_bits hn ha hz hf) _).abs.mono
    (le_trans (by unfold budget WL.tailWidth;omega) (reserve n b j))
end GraphRegularity.Gate.Trial
