import GraphRegularity.Light
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace GraphRegularity.Words
variable {V : Type} [Fintype V]

theorem square_norm {d : V → ℝ} (hd : ∀ v, 0 < d v) (S : V → Bool) :
    ‖atom d (S,S)‖ = ∑ v, if S v then d v else 0 := by
  have hn : 0 ≤ ∑ v, if S v then d v else 0 := by
    apply sum_nonneg
    intro v _
    split
    · exact (hd v).le
    · exact le_rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) hn,EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type,sq (∑ v, _),sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hi : S i <;> cases hj : S j <;> simp [atom,inside,hi,hj,root_sq hd]

variable {k q : ℕ} {d : Word k q → ℝ}

def fiber (d : Word k q → ℝ) (l : Fin k) (a : Fin q) (v : Word k q) :=
  light d v && decide (v l = a)

theorem norm_sum (hd : ∀ v, 0 < d v) (l : Fin k) :
    (∑ a, ‖atom d (fiber d l a,fiber d l a)‖) ≤ mass d := by
  simp_rw [square_norm hd]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  cases h : light d v <;> simp [fiber,h,(hd v).le]

theorem split_probe (y : Vec (Word k q × Word k q)) :
    ⟪y,probe d⟫ = ∑ l : Fin k,
      (⟪y,atom d (light d,light d)⟫ -
       q * ∑ a, ⟪y,atom d (fiber d l a,fiber d l a)⟫) := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  have he (l : Fin k) :
      ((∑ p, y p * atom d (light d,light d) p) -
       q * ∑ a, ∑ p, y p * atom d (fiber d l a,fiber d l a) p) =
      ∑ p, (y p * atom d (light d,light d) p -
       q * ∑ a, y p * atom d (fiber d l a,fiber d l a) p) := by
    rw [sum_comm (f := fun a p => y p * atom d (fiber d l a,fiber d l a) p),
      mul_sum,← sum_sub_distrib]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have ht (l : Fin k) :
      (∑ a, y p * atom d (fiber d l a,fiber d l a) p) =
        if p.1 l = p.2 l then y p * atom d (light d,light d) p else 0 := by
    rw [Fintype.sum_eq_single (p.1 l)]
    · cases hu : light d p.1 <;> cases hv : light d p.2 <;>
        by_cases hh : p.1 l = p.2 l <;>
        simp [atom,inside,fiber,hu,hv,hh,show p.2 l = p.1 l ↔ p.1 l = p.2 l from eq_comm]
    · intro a ha
      simp [atom,inside,fiber,Ne.symm ha]
  simp_rw [ht]
  simp only [probe,stat,WithLp.ofLp_toLp]
  by_cases h : inside (light d,light d) p
  · rw [ite_eq_left h,sum_mul,mul_sum]
    apply sum_congr rfl
    intro l _
    by_cases hh : p.1 l = p.2 l <;> simp [center,hh,atom,h]
    ring
  · simp [atom,h]

open scoped Classical in
theorem residual_probe (hd : ∀ v, 0 < d v) (y : Vec (Word k q × Word k q))
    (m : ℝ) (hm : 0 ≤ m) (hu : ∀ C, |⟪y,atom d C⟫| ≤ m * ‖atom d C‖) :
    ⟪y,probe d⟫ ≤ k * ((q+1:ℝ) * (m * mass d)) := by
  rw [split_probe]
  apply le_trans (b := ∑ _ : Fin k, (q+1:ℝ) * (m * mass d)) _ (by simp)
  apply sum_le_sum
  intro l _
  have h1 : ⟪y,atom d (light d,light d)⟫ ≤ m * mass d :=
    (le_abs_self _).trans ((hu _).trans
      (mul_le_mul_of_nonneg_left (atom_bound hd _) hm))
  have h2 : |∑ a, ⟪y,atom d (fiber d l a,fiber d l a)⟫| ≤ m * mass d := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (norm_sum hd l) hm)
    rw [mul_sum]
    exact sum_le_sum fun _ _ => hu _
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 (Nat.cast_nonneg (α := ℝ) q)
  change ⟪y,_⟫ - _ * (∑ a, ⟪y,atom d (fiber d l a,fiber d l a)⟫) ≤ _
  linarith

open scoped Classical in
theorem pseudo_test {r : ℕ} (hr : 0 < r) (A : Mat V) {d : V → ℝ} {B : ℝ}
    (h : Pseudo A d r B) (z : Vec (V × V)) (K L : ℝ)
    (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hz : ‖z‖ ≤ mass d * L)
    (ht : ∀ y : Vec (V × V), ∀ m : ℝ, 0 ≤ m →
      (∀ C, |⟪y, atom d C⟫| ≤ m * ‖atom d C‖) →
      ⟪y,z⟫ ≤ K * (m * mass d)) :
    ⟪input A d,z⟫ * Real.sqrt r ≤ (K + L * Real.sqrt r) * B := by
  let x := input A d
  let a := atom d
  obtain ⟨i,hi,hs⟩ := small_step x a r hr
  have hm := mass_nn h.1
  have hφ : phi x a i * mass d * Real.sqrt r ≤ B := by
    rw [mul_right_comm, mul_comm _ (mass d)]
    exact (mul_le_mul_of_nonneg_left hs hm).trans h.2
  have hy : ‖approx x a i‖ * mass d ≤ B :=
    (mul_comm _ _).trans_le (pseudo_mono A h hi.le).2
  have hp : ⟪approx x a i,z⟫ ≤ B * L := by
    apply (le_abs_self _).trans
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy hl
  have he := ht _ _ (norm_nonneg _) (residual x a i)
  rw [inner_sub_left] at he
  have hx := (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl hp)
  have ht' := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg r)
  have hg := mul_le_mul_of_nonneg_left hφ hk
  change ⟪x,z⟫ * _ ≤ _
  unfold phi at hg
  linarith only [ht',hg]

theorem obstruction (hq : 1 < (q:ℝ)) {r : ℕ} (hr : 0 < r)
    {C : ℝ} (h : Pseudo (adj k q) d r (C * total (adj k q))) :
    (k:ℝ) / 2 * Real.sqrt r ≤
      (k * (q+1:ℝ) + 4 * Real.sqrt ((k:ℝ)*(q-1)) * Real.sqrt r) * C := by
  let A := adj k q
  have hn : 0 < total A := by
    rw [← mass_degree,mass]
    have hN : Nonempty (Word k q) := by
      have hh : 0 < q := by exact_mod_cast (show 0 < (q:ℝ) by linarith)
      exact ⟨fun _ => ⟨0,hh⟩⟩
    apply sum_pos _ univ_nonempty
    intro v _
    rw [regular]
    exact pow_pos (by linarith) _
  let L := 4 * Real.sqrt (k * (q-1:ℝ))
  have he := pseudo_test hr A h (probe d) (k * (q+1:ℝ)) L
    (by unfold L; positivity) (by positivity)
    (by unfold L; rw [mul_left_comm]; exact (norm_probe h.1 hq).trans_eq (by ring))
    (fun y m hm hu => by rw [mul_assoc]; exact residual_probe h.1 y m hm hu)
  apply le_of_mul_le_mul_right _ hn
  have hx : k * (total A / 2) ≤ ⟪input A d,probe d⟫ := probe_input h.1 hq
  have ht := (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg r)).trans he
  unfold L at ht
  linarith only [ht]

end GraphRegularity.Words
