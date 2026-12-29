import Spanning.RootAvailable
import Spanning.TotalMain
import Spanning.ScalePoly

namespace Spanning.Total
open Random Scales Finset Adjacency

def softRate (n : ℕ) := 4000000000*(Nat.clog 2 n)^6 + (10*Nat.clog 2 n+15)

theorem soft_rate_poly : Poly softRate :=
  ((constant 4000000000).mul (logarithm.power 6)).add
    (((constant 10).mul logarithm).add (constant 15))

theorem soft_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (ep : 0 < ε) (es : ε < 1) :
    let L := (Nat.clog 2 n:ℝ)
    32768000*n*L^6/ε ≤ (softRate n:ℝ)*n/ε ∧
    3081216000*n*L^6/ε+10*L+15 ≤ (softRate n:ℝ)*n/ε := by
  intro L
  have u : ε ≤ (n:ℝ) := es.le.trans (by exact_mod_cast hn)
  have a := mul_le_mul_of_nonneg_left u (show 0 ≤ 10*L+15 by positivity)
  have b : 0 ≤ (n:ℝ)*L^6 := by positivity
  have c : 0 ≤ (10*L+15)*n := by positivity
  unfold softRate L at *
  push_cast
  constructor
  · apply div_le_div_of_nonneg_right _ ep.le
    linarith
  · rw [le_div_iff₀ ep,add_mul,add_mul,div_mul_cancel₀ _ ep.ne']
    linarith

open Classical in
theorem real_upper :
    Poly softRate ∧ Polylog reader (fun _ _ => True) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 →
        let L := Nat.clog 2 n
        ∃ R ≤ L*(n+1), ∃ b : ℕ, (b:ℝ) ≤ (softRate n:ℝ)*n/ε ∧
          Fintype.card (Port.Tape n L R) = 2^b ∧ ∀ I : Input n,
          (∀ z : Port.Tape n L R, Safe I (build R z I) ∧
            ((build R z I).steps:ℝ) ≤ (softRate n:ℝ)*n/ε) ∧
          (univ.filter fun z : Port.Tape n L R =>
            ¬Sound I ε (build R z I).val).card*n^95 ≤ 2^b := by
  refine ⟨soft_rate_poly,fast,?_⟩
  intro n hn ε ep es L
  obtain ⟨_,tape,bits,main⟩ := theorem_1_1_upper n ep es
  obtain ⟨u,h⟩ := soft_bound hn ep es
  refine ⟨_,Sampling.Machine.counter_limit ep n L,_,bits.trans u,tape,fun I => ?_⟩
  exact ⟨fun z => ⟨((main I).1 z).1,((main I).1 z).2.trans h⟩,(main I).2.trans_eq tape⟩

end Spanning.Total
