import KeyLayout
namespace GraphRegularity.Gate.Key
open Machine Cost DPTime Finset
variable {n r b D : ℕ} {w : DistQ n} {U X : Finset (Fin n)}
structure Input (b D : ℕ) (w : DistQ n) : Prop where
  hw : WL.Sized b w
  nn : ∀ i, 0 ≤ w i
  hd : D ≤ b
def Valid (n b : ℕ) (e : Expr) := Expr.Small b e ∧ e.ops ≤ K n
theorem good {e : Expr} (h : Valid n b e) (p : 0 ≤ e.value) : Good (width n b) e.value :=
  ⟨fits_bits ((Expr.valBits h.1).mono (by unfold Expr.width; gcongr; exact h.2)),p⟩
theorem sumBound (b : ℕ) (f : Fin n → ℚ) (h : ∀ i, Bits b (f i:ℝ)) :
    WL.Valid b n (collect (fun i => .lit (f i))) := by
  simpa [WL.Valid] using collectBudget (b := b) (k := 0) (fun i => Expr.lit (f i))
    (fun i => ⟨h i,le_rfl⟩)
theorem countBound (X : Finset (Fin n)) (b : ℕ) : Valid n b (countE X) := by
  have t := sumBound b (fun i => if mark X i then 1 else 0) (by
    intro i
    split
    · rw [Rat.cast_one]; exact Bits.one
    · rw [Rat.cast_zero]; exact Bits.zero)
  exact ⟨t.1,t.2.trans (by unfold K; omega)⟩
theorem countValue (X : Finset (Fin n)) : (countE X).value = X.card := by
  simp only [countE,collected,Expr.value,mark,decide_eq_true_eq]
  rw [← sum_filter]
  simp

variable (C : Fin r → Cut (Fin n))
theorem fieldBound (h : Input b D w) (U X : Finset (Fin n)) (p : Idx r) :
    Valid n b (fieldE C U X w D p) := by
  have f (S : Finset (Fin n)) : WL.Valid b n (collect (termE C w S p)) := by
    apply sumBound
    intro i
    split
    · exact h.hw i
    · rw [Rat.cast_zero]; exact Bits.zero
  have d : Expr.Small b (.lit D) := by
    change Bits b ((D:ℚ):ℝ)
    rw [Rat.cast_natCast]; exact Bits.nat h.hd
  exact ⟨⟨⟨d,(f X).1⟩,(f U).1⟩,by
    have u := (f X).2
    have v := (f U).2
    simp only [K,fieldE,Expr.ops]; omega⟩
theorem sumEq (w : DistQ n) (X : Finset (Fin n)) (p : Idx r) :
    (collect (termE C w X p)).value = qPart w C X p := by
  rw [collected,qPart]
  conv => rhs; arg 1; rw [← inter_univ X,inter_comm,← filter_mem_eq_inter]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  simp [termE,mark,tag,Expr.value,ite_and]

theorem ratio (h : Input b D w) (sx : X ⊆ U) (p : Idx r) :
    let x := (fieldE C U X w D p).value
    0 ≤ x ∧ ⌊x⌋₊ = ((qCode w C D U X).2 p).val := by
  have pos (v : Fin n) : 0 ≤ (if tag C p v then w v else 0) := by
    split; exact h.nn _; exact le_rfl
  have u : 0 ≤ qPart w C U p := sum_nonneg (fun i _ => pos i)
  have v : 0 ≤ qPart w C X p := sum_nonneg (fun i _ => pos i)
  have g : qPart w C X p ≤ qPart w C U p :=
    sum_le_sum_of_subset_of_nonneg sx (fun i _ _ => pos i)
  simp only [fieldE,Expr.value,eval,sumEq,qCode]
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg D) v) u,(min_eq_right ?_).symm⟩
  apply Nat.floor_le_of_le
  rcases u.eq_or_lt with e|e
  · rw [← e,div_zero]; exact Nat.cast_nonneg _
  exact (div_le_iff₀ e).mpr (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
end GraphRegularity.Gate.Key
