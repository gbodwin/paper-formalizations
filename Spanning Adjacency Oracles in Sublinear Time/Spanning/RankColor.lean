import Spanning.RankAll
import Spanning.RegularEntries

namespace Spanning.Shuffle
open Random Finset Color Prepare
variable {n w b D : ℕ} {A : Type}

def color (n : ℕ) (dp : 0 < D) (f : (Vertex n → ℕ) → Code A) :=
  issue (fun _ => Program.ask D dp) f (List.finRange n) (fun _ => 0)

theorem color_law (loss : Option A → ℚ) (dp : 0 < D) (f : (Vertex n → ℕ) → Code A) :
    Program.ideal loss (color n dp f) =
      expectation (words (Vertex n) (range D)) (fun z => Program.ideal loss (f z)) := by
  refine full_law loss (fun _ => range D) (fun _ i => i) (fun _ => Program.ask D dp)
    f (fun _ => ⟨0,mem_range.mpr dp⟩) ?_ _
  intro j g
  rw [Program.ideal,mean,expectation,card_range]

theorem color_budget (dp : 0 < D) (large : D ≤ 2^w) (f : (Vertex n → ℕ) → Code A)
    (done : ∀ z, Program.budget w (f z) b) : Program.budget w (color n dp f) (b+n) := by
  unfold color
  rw [show b+n = b+(List.finRange n).length*1 by simp]
  apply issue_bound _ f _ done
  intro j g u h
  rw [Program.budget]
  exact ⟨large,fun i _ => h i⟩

def lottery (I : Input n) (dp : 0 < D) (k : ℕ) : Code (Prepare.Tape n) :=
  color n dp fun z => rows I k (fun t => .stop (some (z,t)))

theorem draw_budget (I : Input n) (dp : 0 < D) (k : ℕ) (large : n ≤ 2^w) (wide : D ≤ 2^w) :
    Program.budget w (lottery I dp k) (n*min k n+n) := by
  apply color_budget dp wide
  intro z
  rw [← zero_add (n*min k n)]
  exact rows_budget I k large _ (fun _ => trivial)

def truncate (k : ℕ) (p : Prepare.Tape n) : Prepare.Tape n :=
  (p.1,fun v => (p.2 v).take k)

theorem lottery_ideal (I : Input n) (dp : 0 < D) (k : ℕ)
    (loss : Option (Prepare.Tape n) → ℚ) :
    Program.ideal loss (lottery I dp k) =
      expectation (domain I D) (fun z => loss (some (truncate k z))) := by
  rw [lottery,color_law]
  simp only [rows_ideal,Program.ideal,expectation,domain,sum_product,card_product,
    Nat.cast_mul,Sampling.sum_rat_div,div_div,truncate]
  rw [mul_comm]

end Spanning.Shuffle
