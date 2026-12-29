import Directed.MakeLP
namespace Directed.Maker
open Finset LP Fair
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [LinearOrder J]

noncomputable def lift {X : Type} (x : X → ℚ) (j : X) : ℝ := x j
noncomputable def mat (A : I → J → ℚ) (i : I) (j : J) : ℝ := A i j

theorem lifted {A : I → J → ℚ} {b : I → ℚ} {d x : J → ℚ} {y : I → ℚ}
    (hx : LP.Primal (mat A) (lift b) (lift x)) (hy : LP.Dual (mat A) (lift d) (lift y)) :
    let z := lift (solve A b d x y)
    LP.Primal (mat A) (lift b) z ∧ ∃ g, LP.Dual (mat A) (lift d) g ∧
      (∑ j, lift d j*z j) = (∑ i, lift b i*g i) := by
  have px : LP.Primal A b x := by
    constructor
    · intro j; exact (Rat.cast_nonneg (K:=ℝ)).mp (hx.1 _)
    intro i
    apply (Rat.cast_le (K:=ℝ)).mp
    simp only [cast_sum,Rat.cast_mul]
    exact hx.2 _
  have dy : LP.Dual A d y := by
    constructor
    · intro i; exact (Rat.cast_nonneg (K:=ℝ)).mp (hy.1 _)
    intro j
    apply (Rat.cast_le (K:=ℝ)).mp
    simp only [cast_sum,Rat.cast_mul]
    exact hy.2 _
  obtain ⟨pf,g,dg,e⟩ := solve_spec px dy
  refine ⟨⟨fun j => Rat.cast_nonneg.mpr (pf.1 j),?_⟩,lift g,
    ⟨fun i => Rat.cast_nonneg.mpr (dg.1 i),?_⟩,?_⟩
  · intro i
    simpa only [cast_sum,Rat.cast_mul,mat,lift] using (Rat.cast_le (K:=ℝ)).mpr (pf.2 i)
  · intro j
    simpa only [cast_sum,Rat.cast_mul,mat,lift] using (Rat.cast_le (K:=ℝ)).mpr (dg.2 j)
  · simpa only [cast_sum,Rat.cast_mul,lift] using congrArg (fun q : ℚ => (q:ℝ)) e
end Directed.Maker
