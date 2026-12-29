import PublicGoods.Envelope
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n k : ℕ}

def rows (D : Data n k) (t : QV n) (ids : List (Fin n)) :=
  (ids ×ˢ List.finRange (k+1)).map (fun p => (D p.1 p.2).shift (t p.1))

theorem rows_length (D : Data n k) (t : QV n) (ids : List (Fin n)) :
    (rows D t ids).length = ids.length * (k+1) := by
  simp only [rows,List.length_map,List.length_product,List.length_finRange]

theorem rows_iff (D : Data n k) (t : QV n) (ids : List (Fin n)) (x : RV n) (z : ℝ) :
    Holds (rows D t ids) x z ↔ ∀ i ∈ ids, z + t i ≤ pay D x i := by
  simp only [Holds,rows,List.forall_mem_map,Prod.forall,List.mem_product,List.mem_finRange,
    and_true,Row.eval_shift,le_sub_iff_add_le,le_pay]
  exact ⟨fun h i hi j => h i j hi,fun h i j hi => h i hi j⟩

def upper (D : Data n k) (i : Fin n) :=
  solve (List.finRange n) (rows D 1 [i])

theorem upper_iff (D : Data n k) (i : Fin n) :
    (upper D i).value ≤ 0 ↔ ∀ x ∈ Box, pay D x i ≤ 1 := by
  have h : Optimal (List.finRange n) (rows D 1 [i]) (upper D i) := solution _ _
  obtain ⟨hb,_,_,hr,hub⟩ := h
  rw [rows_iff] at hr
  constructor
  · intro hv x hx
    have hp := hub x hx (fun j hj => False.elim (hj (List.mem_finRange _)))
      (min 1 (pay D x i - 1)) (min_le_left _ _)
      ((rows_iff _ _ _ _ _).mpr (by
        simp only [List.mem_singleton,forall_eq,Pi.one_apply,Rat.cast_one]
        exact (le_sub_iff_add_le.mp (min_le_right _ _))))
    have hle := hp.trans (Rat.cast_nonpos.mpr hv)
    rcases min_le_iff.mp hle with e|e <;> linarith
  intro h1
  have hp := (hr i (by simp)).trans (h1 _ hb)
  simp only [Pi.one_apply,Rat.cast_one] at hp
  exact Rat.cast_nonpos.mp (show ((upper D i).value:ℝ) ≤ 0 by linarith)

def low (r : Row n) := r.bias + ∑ j, min (r.coeff j) 0

theorem low_iff (r : Row n) : 0 ≤ low r ↔ ∀ x ∈ Box, 0 ≤ r.eval x := by
  constructor
  · intro h x hx
    have a : (0 : ℝ) ≤ low r := Rat.cast_nonneg.mpr h
    simp only [low,Rat.cast_add,Rat.cast_sum,Rat.cast_min,Rat.cast_zero] at a
    exact a.trans (add_le_add_right (Finset.sum_le_sum fun j _ =>
      (mul_bounds (r.coeff j) (x j) (hx.1 j) (hx.2 j)).1) _)
  intro h
  let x : RV n := fun j => if r.coeff j < 0 then 1 else 0
  have hx : x ∈ Box := by
    constructor <;> intro j <;> simp only [x,Pi.zero_apply,Pi.one_apply] <;> split <;> simp
  have he : (low r : ℝ) = r.eval x := by
    simp only [low,Rat.cast_add,Rat.cast_sum,Rat.cast_min,Rat.cast_zero,Row.eval]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : r.coeff j < 0
    · simp [x,e,min_eq_left (Rat.cast_nonpos.mpr e.le : (r.coeff j : ℝ) ≤ 0)]
    simp [x,e,min_eq_right (Rat.cast_nonneg.mpr (le_of_not_gt e) : (0 : ℝ) ≤ r.coeff j)]
  exact Rat.cast_nonneg.mp (he.symm ▸ h x hx : (0 : ℝ) ≤ low r)

def Valid (D : Data n k) : Prop :=
  (∀ i j t, t ≠ i → 0 < (D i j).coeff t) ∧
  (∀ i j, 0 ≤ low (D i j)) ∧ ∀ i, (upper D i).value ≤ 0

instance validDec (D : Data n k) : Decidable (Valid D) := by unfold Valid; infer_instance

theorem valid_iff (D : Data n k) : Valid D ↔
    (∀ i j t, t ≠ i → 0 < (D i j).coeff t) ∧ Set.MapsTo (pay D) Box Box := by
  constructor
  · rintro ⟨he,hl,hu⟩
    exact ⟨he,fun x hx => ⟨fun i => (le_pay _ _ _ _).mpr (fun j =>
      (low_iff _).mp (hl i j) x hx),fun i => (upper_iff _ _).mp (hu i) x hx⟩⟩
  rintro ⟨he,hm⟩
  exact ⟨he,fun i j => (low_iff _).mpr fun x hx => le_trans ((hm hx).1 i) (pay_le _ _ i j),
    fun i => (upper_iff _ _).mpr fun x hx => (hm hx).2 i⟩

noncomputable def economy (D : Data n k) (h : Valid D) : Economy (Fin n) where
  u := pay D
  range := ((valid_iff D).mp h).2
  cont := (pay_cont D).continuousOn
  ext := fun _ _ hxy i he => externality D h.1 hxy i he
  conc := pay_conc D

end PublicGoods.Exact
