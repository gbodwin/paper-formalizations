import Directed.FairBind
noncomputable section
namespace Directed.Fair
open Finset Adaptive
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem cast_sum (s : Finset I) (f : I → ℚ) : ((∑ i ∈ s, f i : ℚ):ℝ) = ∑ i ∈ s, (f i:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp only [sum_insert h,Rat.cast_add,ih]

theorem rational_strong {A : I → J → ℝ} {b : I → ℝ} {d x : J → ℝ} {y : I → ℝ}
    (hx : LP.Primal A b x) (hy : LP.Dual A d y) (ra : ∀ i j, RatVal (A i j))
    (rb : ∀ i, RatVal (b i)) (rd : ∀ j, RatVal (d j))
    (rx : ∀ j, RatVal (x j)) (ry : ∀ i, RatVal (y i)) :
    ∃ f g, LP.Primal A b f ∧ LP.Dual A d g ∧ (∑ j, d j*f j) = (∑ i, b i*g i) ∧
      ∀ j, RatVal (f j) := by
  unfold RatVal at *
  choose a ha using ra
  choose B hB using rb
  choose D hD using rd
  choose X hX using rx
  choose Y hY using ry
  have px : LP.Primal a B X := by
    constructor
    · intro j; exact (Rat.cast_nonneg (K:=ℝ)).mp (by rw [hX]; exact hx.1 _)
    intro i
    apply (Rat.cast_le (K:=ℝ)).mp
    simp only [cast_sum,Rat.cast_mul,hX,ha,hB]
    exact hx.2 _
  have dy : LP.Dual a D Y := by
    constructor
    · intro i; exact (Rat.cast_nonneg (K:=ℝ)).mp (by rw [hY]; exact hy.1 _)
    intro j
    apply (Rat.cast_le (K:=ℝ)).mp
    simp only [cast_sum,Rat.cast_mul,hY,ha,hD]
    exact hy.2 _
  obtain ⟨f,g,pf,dg,e⟩ := LP.strong px dy
  refine ⟨fun j => f j,fun i => g i,⟨fun j => Rat.cast_nonneg.mpr (pf.1 j),?_⟩,
    ⟨fun i => Rat.cast_nonneg.mpr (dg.1 i),?_⟩,?_,fun j => ⟨f j,rfl⟩⟩
  · intro i
    simpa only [cast_sum,Rat.cast_mul,ha,hB] using (Rat.cast_le (K:=ℝ)).mpr (pf.2 i)
  · intro j
    simpa only [cast_sum,Rat.cast_mul,ha,hD] using (Rat.cast_le (K:=ℝ)).mpr (dg.2 j)
  · simpa only [cast_sum,Rat.cast_mul,hD,hB] using congrArg (fun q : ℚ => (q:ℝ)) e
end Directed.Fair
