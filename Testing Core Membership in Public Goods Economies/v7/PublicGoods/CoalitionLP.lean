import PublicGoods.Assemble
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n k : ℕ}

def team (ids : List (Fin n)) := {i | i ∈ ids}

def gain (D : Data n k) (a : QV n) (ids : List (Fin n)) :=
  solve ids (rows D (payQ D a) ids)

theorem gain_iff (D : Data n k) (a : QV n) (ids : List (Fin n)) (x : RV n) (z : ℝ) :
    Holds (rows D (payQ D a) ids) x z ↔ ∀ i ∈ ids, z + pay D (liftQ a) i ≤ pay D x i := by
  simp only [rows_iff,cast_pay]

theorem gain_spec (D : Data n k) (a : QV n) (ids : List (Fin n)) :
    Optimal ids (rows D (payQ D a) ids) (gain D a ids) := solution _ _

theorem gain_block (D : Data n k) (h : Valid D) (a : QV n) (ids : List (Fin n))
    (hne : ids ≠ []) (hv : 0 < (gain D a ids).value) :
    (economy D h).Blocks (liftQ a) (team ids) (liftQ (gain D a ids).point) := by
  obtain ⟨hx,hf,_,hr,_⟩ := gain_spec D a ids
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil ids hne
  refine ⟨⟨j,hj⟩,hx,hf,fun i hi => ?_⟩
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (Rat.cast_pos.mpr hv)) ((gain_iff _ _ _ _ _).mp hr i hi)

theorem block_gain (D : Data n k) (h : Valid D) (a : QV n) (ids : List (Fin n))
    {x : RV n} (hb : (economy D h).Blocks (liftQ a) (team ids) x) :
    0 < (gain D a ids).value := by
  obtain ⟨⟨j,hj⟩,hx,hs,hu⟩ := hb
  let g := fun i => pay D x i - pay D (liftQ a) i
  obtain ⟨i,hi,hm⟩ := ids.toFinset.exists_min_image g ⟨j,List.mem_toFinset.mpr hj⟩
  have hz : (0 : ℝ) < min 1 (g i) := lt_min zero_lt_one
    (sub_pos.mpr (hu i (List.mem_toFinset.mp hi)))
  apply Rat.cast_pos.mp (lt_of_lt_of_le hz _)
  apply (gain_spec D a ids).2.2.2.2 x hx hs _ (min_le_left _ _)
  exact (gain_iff _ _ _ _ _).mpr fun t ht =>
    le_sub_iff_add_le.mp ((min_le_right _ _).trans (hm t (List.mem_toFinset.mpr ht)))

def feasibleQ (a : QV n) : Prop := ∀ i, 0 ≤ a i ∧ a i ≤ 1
instance feasibleDec (a : QV n) : Decidable (feasibleQ a) := by unfold feasibleQ; infer_instance

theorem feasible_iff (a : QV n) : feasibleQ a ↔ liftQ a ∈ Box := by
  constructor
  · intro h
    exact ⟨fun i => Rat.cast_nonneg.mpr (h i).1, fun i =>
      by change (a i : ℝ) ≤ 1; exact_mod_cast (h i).2⟩
  intro h i
  have hi : (a i : ℝ) ≤ 1 := h.2 i
  exact ⟨Rat.cast_nonneg.mp (h.1 i : (0 : ℝ) ≤ a i), by exact_mod_cast hi⟩

structure Witness (n : ℕ) where
  ids : List (Fin n)
  point : QV n
  value : ℚ

def check (D : Data n k) (a : QV n) (w : Witness n) : Bool :=
  decide (w.ids ≠ [] ∧ feasibleQ w.point ∧ (∀ i, i ∉ w.ids → w.point i = 0) ∧
    0 < w.value ∧ ∀ i ∈ w.ids, w.value + payQ D a i ≤ payQ D w.point i)

theorem check_sound (D : Data n k) (h : Valid D) (a : QV n) (w : Witness n)
    (hw : check D a w) :
    (economy D h).Blocks (liftQ a) (team w.ids) (liftQ w.point) := by
  obtain ⟨hne,hb,hs,hv,hu⟩ := of_decide_eq_true hw
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil w.ids hne
  refine ⟨⟨i,hi⟩,(feasible_iff _).mp hb,fun j hj => ?_,fun j hj => ?_⟩
  · simp [liftQ,hs j hj]
  change pay D _ _ < pay D _ _
  rw [← cast_pay,← cast_pay,Rat.cast_lt]
  exact lt_of_lt_of_le (lt_add_of_pos_left _ hv) (hu j hj)

def certificate (ids : List (Fin n)) (u : Answer n) : Witness n := ⟨ids,u.point,u.value⟩

theorem check_gain (D : Data n k) (a : QV n) (ids : List (Fin n))
    (hne : ids ≠ []) (hv : 0 < (gain D a ids).value) :
    check D a (certificate ids (gain D a ids)) := by
  obtain ⟨hx,hf,_,hr,_⟩ := gain_spec D a ids
  apply decide_eq_true
  refine ⟨hne,(feasible_iff _).mpr hx,fun i hi => ?_,hv,fun i hi => ?_⟩
  · exact Rat.cast_eq_zero.mp (hf i hi : ((gain D a ids).point i : ℝ) = 0)
  have hp := (gain_iff _ _ _ _ _).mp hr i hi
  rw [← cast_pay,← cast_pay,← Rat.cast_add,Rat.cast_le] at hp
  exact hp

end PublicGoods.Exact
