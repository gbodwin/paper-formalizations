import PublicGoods.DetWidth
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {d b : ℕ}

abbrev Job (d : ℕ) := List (ℚ × Row d)
abbrev Id (L : Job d) := Fin L.length
def light (L : Job d) (b : ℕ) :=
  ∀ r ∈ L, Small b r.1 ∧ Sized b r.2

structure Ticket (L : Job d) where
  x : QV d
  z : ℚ
  w : Id L → ℚ
  u : QV d

def Primal (L : Job d) (x : RV d) (z : ℝ) :=
  x ∈ Box ∧ ∀ r ∈ L, (r.1:ℝ)*z ≤ r.2.eval x

def Verify (L : Job d) (t : Ticket L) : Prop :=
  feasibleQ t.x ∧
  (∀ i : Id L, (L.get i).1 * t.z ≤ (L.get i).2.evalQ t.x) ∧
  (∀ i, 0 ≤ t.w i) ∧ (∀ j, 0 ≤ t.u j) ∧
  (∑ i, t.w i * (L.get i).1) = 1 ∧
  (∀ j, (∑ i, t.w i * (L.get i).2.coeff j) ≤ t.u j) ∧
  (∑ i, t.w i * (L.get i).2.bias) + (∑ j, t.u j) ≤ t.z

instance (L : Job d) (t : Ticket L) : Decidable (Verify L t) := by
  unfold Verify
  infer_instance

def checkLP (L : Job d) (t : Ticket L) : Bool := decide (Verify L t)

theorem verified_primal {L : Job d} {t : Ticket L} (h : Verify L t) :
    Primal L (liftQ t.x) t.z := by
  refine ⟨(feasible_iff _).mp h.1,fun r hr => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  rw [← Row.cast_eval,← Rat.cast_mul,Rat.cast_le]
  exact h.2.1 i

theorem certified_bound {L : Job d} {t : Ticket L} (h : Verify L t)
    {y : RV d} (hy : y ∈ Box) :
    ∑ i, (t.w i : ℝ) * (L.get i).2.eval y ≤ (t.z : ℝ) := by
  obtain ⟨_,_,_,hu,_,hs,he⟩ := h
  have e (i : Id L) : (t.w i : ℝ) * (L.get i).2.eval y =
      (t.w i : ℝ)*(L.get i).2.bias + ∑ j, ((t.w i : ℝ)*(L.get i).2.coeff j)*y j := by
    simp [Row.eval,mul_add,mul_assoc,Finset.mul_sum]
  have f (j : Fin d) :
      (∑ i, ((t.w i : ℝ)*(L.get i).2.coeff j)*y j) ≤ (t.u j : ℝ) := by
    have hb := (Rat.cast_le (K := ℝ)).mpr (hs j)
    simp only [Rat.cast_sum,Rat.cast_mul] at hb
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hb (hy.1 j)).trans
      (by simpa using mul_le_mul_of_nonneg_left (hy.2 j) (Rat.cast_nonneg.mpr (hu j) : (0:ℝ) ≤ t.u j))
  have hz := (Rat.cast_le (K := ℝ)).mpr he
  simp only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul] at hz
  simp only [e,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => ((t.w i : ℝ)*(L.get i).2.coeff j)*y j)]
  exact (add_le_add_right (Finset.sum_le_sum fun j _ => f j) _).trans hz

theorem optimal {L : Job d} {t : Ticket L} (h : Verify L t)
    {y : RV d} {v : ℝ} (hy : Primal L y v) : v ≤ (t.z : ℝ) := by
  have hn := congrArg (fun a : ℚ => (a : ℝ)) h.2.2.2.2.1
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_one] at hn
  apply le_trans _ (certified_bound h hy.1)
  calc
    v = (∑ i, (t.w i : ℝ) * (L.get i).1) * v := by rw [hn,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hy.2 _ (L.get_mem i)) (Rat.cast_nonneg.mpr (h.2.2.1 i))

def unitJob (rs : List (Row d)) : Job d := rs.map fun r => (1,r)
def hardJob (rs : List (Row d)) : Job d := rs.map fun r => (0,r)

theorem mixed_iff (rs hs : List (Row d)) (x : RV d) (z : ℝ) :
    Primal (unitJob rs ++ hardJob hs) x z ↔ x ∈ Box ∧ Holds rs x z ∧ Holds hs x 0 := by
  simp only [Primal,Holds,unitJob,hardJob,List.forall_mem_append,List.forall_mem_map,
    Rat.cast_zero,Rat.cast_one,zero_mul,one_mul]

theorem unit_iff (rs : List (Row d)) (x : RV d) (z : ℝ) :
    Primal (unitJob rs) x z ↔ x ∈ Box ∧ Holds rs x z := by
  simp only [Primal,Holds,unitJob,List.forall_mem_map,Rat.cast_one,one_mul]
end PublicGoods.Exact.Bits
