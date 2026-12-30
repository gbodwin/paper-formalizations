import Volume
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Finset
open scoped Classical
noncomputable section
namespace Lanes
variable {m : ℕ}

theorem order (hm : 2 ≤ m) : m ≤ Fintype.card (World m) := by
  obtain ⟨_,b,_⟩ := base hm
  have b' : m ≤ M m := by exact_mod_cast b
  have hd : 0 < D (m^3) := by unfold D P;positivity
  let i : I (m^3) := ⟨0,hd⟩
  have inj : Function.Injective (leaf (left (i,i)) : Fin (width m) → World m) := by
    intro x y h;simpa [leaf] using h
  have e := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at e
  apply le_trans _ e
  unfold width
  have : m ≤ m*M m := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem normalized (hm : 2 ≤ m) :
    (Fintype.card (World m):ℝ)*q1 m ≤ 161*(D (m^3):ℝ)*D (m^3)*m := by
  obtain ⟨a,b,c⟩ := base hm
  have hM : (0:ℝ) < M m := by linarith
  have h := (Nat.cast_le (α := ℝ)).mpr (labels
    (show 1 ≤ m^3 from Nat.one_le_iff_ne_zero.mpr (by positivity)))
  push_cast at h
  have w : (width m:ℝ)*q1 m = 32*m := by
    unfold width q1
    push_cast
    field_simp
  have hl : (1:ℝ) ≤ (D (m^3):ℝ)*D (m^3)*m :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c c) (by linarith)
  unfold World V
  rw [Fintype.card_sum,Fintype.card_prod (α := Label (m^3)) (β := Fin (width m)),Fintype.card_fin (width m),Nat.cast_add,Nat.cast_mul,
    add_mul,mul_assoc _ _ (q1 m),w]
  linarith only [hl,no_core hm,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)]

def q2 (m : ℕ) := q1 m * promote m

theorem lower {margin : ℕ} (hx : margin ≤ 1) (hm : 2 ≤ m) (E : Rule (World m))
    (ok : Works margin (G (m^3) (width m)) E) :
    (D (m^3):ℝ)^3*m^3/2 ≤ expense (q1 m) (q2 m/q1 m) E := by
  have r := (rates hm).1
  rw [q2,mul_div_cancel_left₀ _ r.q0.ne']
  apply le_trans _ (bill hx r (no_core hm) (no_empty hm) (no_promotion hm) E ok)
  apply le_of_eq
  unfold D P
  push_cast
  ring

theorem scale (hm : 2 ≤ m) :
    (Fintype.card (World m):ℝ)*q1 m^2/q2 m ≤ 329728*(D (m^3):ℝ)^3*m^2 := by
  obtain ⟨a,b,c⟩ := base hm
  have r := (rates hm).1
  have he : (Fintype.card (World m):ℝ)*q1 m^2/q2 m =
      (Fintype.card (World m):ℝ)*q1 m * (2048*(D (m^3):ℝ)*m) := by
    have hq := r.q0
    have hD : (0:ℝ) < D (m^3) := by linarith
    have h : (0:ℝ) < m := by linarith
    unfold q2 promote
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_right (normalized hm)
    (show (0:ℝ) ≤ 2048*D (m^3)*m by positivity))
  exact le_of_eq (by ring)

/-- Arbitrarily large orders and arbitrarily small marginal and promotion rates.
The output may be chosen separately after seeing both complete samples. -/
theorem counterexample (C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (F : Graph X) (q r : ℝ),
      N ≤ Fintype.card X ∧ 0 < r ∧ r < q ∧ q ≤ 1 ∧
      q*N ≤ 1 ∧ (r/q)*N ≤ 1 ∧
      ∀ margin ≤ 1, ∀ E : Rule X, Works margin F E →
        C*((Fintype.card X:ℝ)*q^2/r) < expense q (r/q) E := by
  obtain ⟨k,hk⟩ := exists_nat_gt (659456*C)
  let m := k+N+2
  have hm : 2 ≤ m := by unfold m;omega
  have hn : N ≤ m := by unfold m;omega
  obtain ⟨r,a,b⟩ := rates hm
  have pos := mul_pos r.q0 r.p0
  have hd := (base hm).2.2
  have hD : (0:ℝ) < D (m^3) := by linarith
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : promote m < 1 := by nlinarith [r.p0]
  refine ⟨World m,inferInstance,G (m^3) (width m),q1 m,q2 m,hn.trans (order hm),pos,
    (show q2 m < q1 m from mul_lt_of_lt_one_right r.q0 hp),r.q1,
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) r.q0.le).trans a,?_,?_⟩
  · rw [q2,mul_div_cancel_left₀ _ r.q0.ne']
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) r.p0.le).trans b
  intro margin hx E ok
  apply lt_of_lt_of_le _ (lower hx hm E ok)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (scale hm) hc)
  have g : 659456*C < (m:ℝ) := hk.trans_le (Nat.cast_le.mpr (by unfold m;omega))
  have l := mul_lt_mul_of_pos_right g (show (0:ℝ) < (D (m^3):ℝ)^3*m^2 by positivity)
  linarith only [l]
end Lanes
end
