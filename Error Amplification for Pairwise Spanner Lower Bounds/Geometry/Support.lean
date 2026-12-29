import Geometry.Chart
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry.Chart
noncomputable section
variable {D : Type} {q r k F J Y : ℕ}
variable (g : Chart D q r k F J Y)
lemma level (p : Path D q r k) (j : ℕ) (hj : j ≤ F) :
    g.potential p.1.1 (g.point p j) = p.1.2.val + (j : ℤ)*g.rate p.1.1 := by
  rw [eval_pt _ _ _ _ hj]
  unfold z rate offset; ring

lemma step (d : D) (p : Path D q r k) (i : ℕ) (hi : i < F) (ne : d ≠ p.1.1) :
    |g.potential d (g.point p (i+1)) - g.potential d (g.point p i)| < g.rate d := by
  rw [g.eval_pt d _ _ hi,g.eval_pt d _ _ hi.le]
  have lower := (g.bounds p.1.1).1
  have a := mul_nonneg (g.ab d).1 (g.ab p.1.1).1
  have b := mul_nonneg (g.ab d).2.2.1 (g.ab p.1.1).2.2.1
  have h : 0 < (g.a d-g.a p.1.1)^2+(g.b d-g.b p.1.1)^2 := by
    by_cases aa : g.a d = g.a p.1.1
    · have bb : g.b d ≠ g.b p.1.1 := fun h => ne (g.di _ _ aa h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr bb))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr aa)) (sq_nonneg _)
  push_cast
  rw [abs_of_nonneg (by linarith [sq_nonneg (q : ℤ)])]
  unfold rate z
  linarith

lemma separate (p u : Path D q r k) (i j : ℕ) (hi : i ≤ F) (hj : j ≤ F)
    (same : p.1.1 = u.1.1) (he : g.point p i = g.point u j) : p = u ∧ i = j := by
  have h := g.level p i hi
  rw [he,same,g.level u j hj] at h
  have low := (g.bounds u.1.1).2.2.1
  have pos := (g.bounds u.1.1).2.2.2
  have ci : (p.1.2.val : ℤ) < (q : ℤ)^2 := by exact_mod_cast p.1.2.isLt
  have cj : (u.1.2.val : ℤ) < (q : ℤ)^2 := by exact_mod_cast u.1.2.isLt
  have eq : i = j := by
    rcases lt_trichotomy i j with l|e|l
    · have m := mul_le_mul_of_nonneg_right (by omega : (i : ℤ)+1 ≤ j)
        (by omega : 0 ≤ g.rate u.1.1)
      linarith [Nat.cast_nonneg (α := ℤ) u.1.2.val]
    · exact e
    · have m := mul_le_mul_of_nonneg_right (by omega : (j : ℤ)+1 ≤ i)
        (by omega : 0 ≤ g.rate u.1.1)
      linarith [Nat.cast_nonneg (α := ℤ) p.1.2.val]
  subst j
  have x := congrArg (fun v => v.1.val) he
  have y := congrArg (fun v => v.2.1.val) he
  simp only [point,same,add_left_inj] at x y
  exact ⟨Prod.ext (Prod.ext same (Fin.ext (by omega))) (g.ti _ _ x y),rfl⟩

lemma wide (d : D) (p : Path D q r k) (s : Bool) :
    |g.potential d (g.point p (stage F s))| ≤ ((12*F : ℕ) : ℤ)*(g.rate d-1) := by
  generalize g.point p (stage F s) = v
  obtain ⟨a,b,c,e,_⟩ := g.ab d
  obtain ⟨x,x'⟩ := mem_Ico.mp v.1.property
  obtain ⟨y,y'⟩ := mem_Ico.mp v.2.1.property
  obtain ⟨z,z'⟩ := mem_Ico.mp v.2.2.property
  push_cast at x' y' z' ⊢
  have yb : (Y : ℤ) ≤ (F : ℤ)*q := by exact_mod_cast g.yp
  have a' := mul_le_mul b.le x'.le x (by omega)
  have c' := mul_le_mul e.le (show v.2.1.val ≤ 2*((F : ℤ)*q) by omega) y (by omega)
  have lo := mul_le_mul_of_nonneg_left (g.bounds d).2.2.1 (Nat.cast_nonneg (α := ℤ) F)
  unfold potential
  rw [abs_le]
  constructor <;> linarith [mul_nonneg a x,mul_nonneg c y,
    mul_nonneg (Nat.cast_nonneg (α := ℤ) F) (sq_nonneg (q : ℤ))]
end
end Geometry.Chart
