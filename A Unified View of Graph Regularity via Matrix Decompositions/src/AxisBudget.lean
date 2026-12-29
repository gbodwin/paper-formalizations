import JoinedRun
namespace GraphRegularity.Machine
open Cost Algorithmic Algorithmic.Quad
variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n}

/-- The determinant bound also applies to every explicit permutation, even
when the real-valued witness chosen by that permutation is different. -/
theorem order_safe (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ))
    (l : Axes n) (h : l.Nodup) :
    Safe (form (pack M) (pack u)) (stored n b b) (2*n) ((l.map unitVec).map pack) := by
  have g : ∀ i j, Bits (polar n b b 0) (grid (form (pack M) (pack u)) i j) := by
    intro i j
    have a := polarSize (M := pack M) (u := pack u) (d := 0)
      hm hu (bitDelta i) (bitDelta j)
    rwa [Fintype.card_fin] at a
  simp only [List.map_map,Function.comp_def,unit_cast]
  unfold stored
  rw [← show Fintype.card (Bool × Fin n) = 2*n by simp]
  apply pivots (fun _ _ => add_comm _ _) g (A := 1) _ _ h
  constructor
  · intro x y he; simpa using he
  · intro k j
    rw [Matrix.one_apply]; split
    · exact Bits.one
    · exact Bits.zero
  · intro j _; simp
  · intros; rfl

def WordCorrect (n w : ℕ) (e : Expr) :=
  (Expr.run w e).1 = rep e.value ∧ (Expr.run w e).2 ≤ adjOps n * scalarTime w

def ready (M : MatrixQ n) (u : DistQ n) (w : ℕ) : ℕ → List (VecQ n) → Prop
  | 0,_ => True
  | _+1,[] => True
  | t+1,x::l =>
    (∀ y ∈ x::l, WordCorrect n w (equation M u x y) ∧
      WordCorrect n w (sym M u x y) ∧
      ∀ z i, WordCorrect n w (adjust M u x y z i)) ∧
    ((equation M u x x).value = 0 → ready M u w t l) ∧
    ((equation M u x x).value ≠ 0 → ready M u w t (l.map fun y => project M u x y false))

theorem expr_ready {e : Expr} (h : Expr.Small b e) (g : e.ops ≤ adjOps n) :
    WordCorrect n (precision n b) e := by
  obtain ⟨eq,t⟩ := Expr.run_ok h (w := Expr.width (adjOps n) b) (by unfold Expr.width; gcongr)
  exact ⟨eq,t.trans (Nat.mul_le_mul_right _ g)⟩

theorem all_ready (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ))
    {k d : ℕ} {l : List (VecQ n)}
    (h : Safe (form (pack M) (pack u)) d k (l.map pack)) :
    ready M u (precision n (b+d)) k l := by
  induction k generalizing l with
  | zero => trivial
  | succ k ih =>
    cases l with
    | nil => trivial
    | cons x l =>
      rw [List.map_cons,Safe] at h
      rw [ready]
      have e : (equation M u x x).value = 0 ↔ (form (pack M) (pack u)).q (pack x) = 0 := by
        rw [← Rat.cast_eq_zero (α := ℝ) (p := (equation M u x x).value),equation_eq]; rfl
      refine ⟨?_,fun he => ih (h.2.1 (e.mp he)),fun he => ih ?_⟩
      · intro y hy
        have small (a : VecQ n) (ha : a ∈ x::l) (i) : Bits (b+d) (a i:ℝ) :=
          (h.1 (pack a) (by rw [← List.map_cons]; exact List.mem_map.mpr ⟨a,ha,rfl⟩) i).mono (by omega)
        have hx := small x (by simp)
        have hy' := small y hy
        have m (p) := (hm p).mono (Nat.le_add_right b d)
        have u' (i) := (hu i).mono (Nat.le_add_right b d)
        obtain ⟨a,f⟩ := equation_size M u x y m u' hx hy'
        obtain ⟨c,g⟩ := equation_size M u y x m u' hy' hx
        refine ⟨expr_ready a (by unfold adjOps; omega),?_,fun z i => ?_⟩
        · exact expr_ready (b := b+d) (e := sym M u x y) ⟨a,c⟩
            (by rw [sym,Expr.ops]; unfold adjOps; omega)
        · exact (adjustment M u x y m u' hx hy' z i).elim expr_ready
      · have v := h.2.2 (mt e.mpr he)
        simpa only [List.map_map,Function.comp_def,project_eq] using v

theorem explicit_order (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ)) :
    ready M u (precision n (b+stored n b b)) (2*n) ((order n).map unitVec) :=
  all_ready hm hu (order_safe hm hu _ ord_nodup)

end GraphRegularity.Machine
