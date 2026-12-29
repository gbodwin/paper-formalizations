import Strong19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform
variable {V J L : Type} [Fintype V] [Fintype J] [Fintype L]

theorem weak_progress (A Y : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J) (g : V → L)
    {C : Cut V} (hm : Sees g C) {δ : ℝ} (near : ∀ D, |rect (A-Y) D| ≤ δ) :
    |rect (A - coarse A d f) C| ≤ 2*δ + mass d * ‖proj Y d g - proj Y d f‖ := by
  have u : |rect (Y - coarse Y d f) C| ≤ mass d * ‖proj Y d g - proj Y d f‖ := by
    rw [rect_sub,visible Y hd g hm,← rect_sub]
    apply le_trans _ (dist Y hd f g)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    split
    · exact le_rfl
    · simp
  have v : |rect (coarse A d f - coarse Y d f) C| ≤ δ := by
    have h : coarse A d f - coarse Y d f = coarse (A-Y) d f := by
      funext p
      simp [coarse,full,averaged,density,sum_sub_distrib,sub_div,mul_sub]
    rw [h,coarse,transfer (A-Y) f hd C]
    obtain ⟨D,hD⟩ := round_two (A-Y) (fun i => frac d f C.1 (f i))
      (fun i => frac d f C.2 (f i)) (fun _ => frac_bounds f hd C.1 _) (fun _ => frac_bounds f hd C.2 _)
    exact hD.trans (near D)
  have t := near C
  rw [rect_sub] at t u v ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp t).1,(abs_le.mp u).1,(abs_le.mp v).2],
    by linarith only [(abs_le.mp t).2,(abs_le.mp u).2,(abs_le.mp v).1]⟩

theorem signed_sum (z : J → ℝ) {B : ℝ}
    (h : ∀ U : J → Bool, |∑ a, if U a then z a else 0| ≤ B) :
    ∑ a, |z a| ≤ 2*B := by
  let U := fun a => decide (0 ≤ z a)
  have e (a) : |z a| = (if U a then z a else 0) - (if !U a then z a else 0) := by
    by_cases t : 0 ≤ z a
    · simp [U,t,abs_of_nonneg t]
    · simp [U,t,abs_of_neg (lt_of_not_ge t)]
  simp_rw [e,sum_sub_distrib]
  linarith only [(abs_le.mp (h U)).2,(abs_le.mp (h (fun i => !U i))).1]

theorem marginal (A : Mat V) (f : V → J) (U : J → Bool) (S : V → Bool) :
    (∑ a, if U a then side (degree A) f S a else 0) =
    rect A (fun i => U (f i) && S i,fun _ => true) := by
  rw [rect,Fintype.sum_prod_type]
  simp only [side,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (f i)]
  · cases t : S i <;> cases u : U (f i) <;> simp [inside,t,degree,u]
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

omit [Fintype L] in
theorem drift_one (A : Mat V) {α : ℝ} (ha : 0 < α) (he : ∀ i, 0 < observed A α i)
    {d : V → ℝ} (hd : ∀ i, 0 < d i)
    {f : V → J} {g : V → L} (hf : Split g f) {S : V → Bool} (hs : Reads g S)
    {B : ℝ} (h : ∀ C, Sees g C → |rect (A-coarse A d f) C| ≤ B) :
    ∑ i, degree A i * drift f (observed A α) d (f i) S ≤
      Fintype.card V * α + 2*B := by
  let E := A-coarse A d f
  have m : ∑ a, |side (degree E) f S a| ≤ 2*B := by
    apply signed_sum
    intro U
    rw [marginal]
    apply h
    intro p q e
    have t : g p.1 = g q.1 := congrArg Prod.fst e
    simp [inside,hf _ _ t,hs _ _ t]
  have t : ∑ a, vol (fun _ => α) f a = Fintype.card V * α := by
    unfold vol side
    rw [sum_comm]
    simp
  rw [← t,← sum_fiberwise univ f]
  apply le_trans _ (add_le_add le_rfl m)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have e : side (degree E) f S a =
      side (degree A) f S a - vol (degree A) f a * frac d f S a :=
    (row_sum E f a S).symm.trans (row_resid A hd f a S)
  have q : ∑ i ∈ univ.filter (fun i => f i = a), degree A i *
      drift f (observed A α) d (f i) S =
      vol (degree A) f a * drift f (observed A α) d a S := by
    simp only [vol,side,and_true,← sum_filter]
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [q,drift,e]
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  rw [← abs_mul,mul_sub]
  exact (abs_sub_le _ (side (degree A) f S a) _).trans (add_le_add (noise A ha he f a S) le_rfl)

end GraphRegularity.Uniform
