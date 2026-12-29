import PublicGoods.Classify
import PublicGoods.Projection
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n k : ℕ}

def scaled (c : QV n) (r : Row n) : Row n := ⟨r.bias,fun j => r.coeff j * c j⟩

theorem eval_scale (c : QV n) (r : Row n) (x : RV n) :
    (scaled c r).eval x = r.eval (liftQ c * x) := by
  simp [scaled,Row.eval,liftQ,mul_assoc]

theorem scale_surj {ids : List (Fin n)} {x c : RV n} (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc 0 c) (hs : Free ids x) :
    ∃ y ∈ Box, Free ids y ∧ c * y = x := by
  refine ⟨fun i => x i / c i, ⟨fun i => div_nonneg (hx.1 i) (hc i),fun i => ?_⟩,
    fun j hj => by simp [hs j hj],?_⟩
  · change x i / c i ≤ 1
    rcases (hc i).eq_or_lt with e | p
    · simp [← e]
    simpa using (div_le_iff₀ p).mpr (by simpa using hx.2 i : x i ≤ 1 * c i)
  ext i
  change c i * (x i / c i) = x i
  rcases (hc i).eq_or_lt with e | p
  · have he : x i = 0 := le_antisymm ((hx.2 i).trans e.ge) (hx.1 i)
    simp [he]
  exact mul_div_cancel₀ _ p.ne'

def stage (D : Data n k) (a c : QV n) (ids : List (Fin n)) : Answer n :=
  let u := solve ids ((rows D (payQ D a) ids).map (scaled c))
  ⟨c * u.point,u.value,u.volume⟩

theorem stage_optimal (D : Data n k) (a c : QV n) (ids : List (Fin n)) (hc : feasibleQ c) :
    let u := stage D a c ids
    liftQ u.point ∈ Set.Icc 0 (liftQ c) ∧ Free ids (liftQ u.point) ∧
    Holds (rows D (payQ D a) ids) (liftQ u.point) u.value ∧
    ∀ x ∈ Set.Icc 0 (liftQ c), Free ids x → ∀ z : ℝ, z ≤ 1 →
      Holds (rows D (payQ D a) ids) x z → z ≤ u.value := by
  let rs := rows D (payQ D a) ids
  let v := solve ids (rs.map (scaled c))
  have hl : liftQ (c*v.point) = liftQ c * liftQ v.point := by ext; simp [liftQ]
  have hh (y : RV n) (z : ℝ) :
      Holds (rs.map (scaled c)) y z ↔ Holds rs (liftQ c * y) z := by
    simp only [Holds,List.forall_mem_map,eval_scale]
  have h : Optimal ids (rs.map (scaled c)) v := solution _ _
  obtain ⟨hx,hs,_,hr,hub⟩ := h
  have h0 := ((feasible_iff _).mp hc).1
  unfold stage
  dsimp only
  rw [hl]
  refine ⟨⟨fun j => mul_nonneg (h0 j) (hx.1 j),fun j => ?_⟩,
    fun j hj => by simp [hs j hj],(hh _ _).mp hr,?_⟩
  · simpa using (mul_le_mul_of_nonneg_left (hx.2 j) (h0 j))
  intro x hb hf z hz hm
  obtain ⟨y,hy,hf',rfl⟩ := scale_surj h0 hb hf
  exact hub y hy hf' z hz ((hh _ _).mpr hm)

theorem stage_volume (D : Data n k) (a c : QV n) (ids : List (Fin n)) (hi : ids.length ≤ n) :
    (stage D a c ids).volume ≤ cost n k := by
  apply volume_bound _ hi
  rw [List.length_map,rows_length]
  exact Nat.mul_le_mul_right _ hi

open Economy

theorem projected_gain (D : Data n k) (hd : Valid D) (a c : QV n)
    (ha : feasibleQ a) (hc : feasibleQ c) (ids : List (Fin n)) [Nonempty ids.toFinset] :
    let S := ids.toFinset
    let u := stage D a c ids
    let F := (economy D hd).project S
    let t := restrict S (pay D (liftQ a))
    let y := restrict S (liftQ u.point)
    F.Opt (restrict S (liftQ c)) t y ∧ F.gain t y = u.value := by
  let S := ids.toFinset
  let u := stage D a c ids
  let F := (economy D hd).project S
  let t := restrict S (pay D (liftQ a))
  let y := restrict S (liftQ u.point)
  have hS (i : Fin n) : i ∈ S ↔ i ∈ ids := List.mem_toFinset
  obtain ⟨hx,hs,hr,hub⟩ := stage_optimal D a c ids hc
  have hb : y ∈ Set.Icc 0 (restrict S (liftQ c)) := ⟨fun i => hx.1 i,fun i => hx.2 i⟩
  have hpad : pad S y = liftQ u.point := pad_restrict S
    (fun i hi => hs i (fun h => hi ((hS i).mpr h)))
  have hlo : (u.value : ℝ) ≤ F.gain t y := by
    apply (Finset.le_inf'_iff _ _).mpr
    intro i _
    change (u.value : ℝ) ≤ pay D (pad S y) i.val - pay D (liftQ a) i.val
    rw [hpad]
    exact le_sub_iff_add_le.mpr ((gain_iff _ _ _ _ _).mp hr i.val ((hS _).mp i.prop))
  have hhi (b : Vec S) (hh : b ∈ Set.Icc 0 (restrict S (liftQ c))) :
      F.gain t b ≤ u.value := by
    have hp := pad_le S ((feasible_iff _).mp hc).1 hh
    refine hub (pad S b) hp (fun i hi => pad_sup S b i (fun h => hi ((hS _).mp h))) _ ?_ ?_
    · obtain ⟨i⟩ := (inferInstance : Nonempty S)
      have he : b ∈ Box := ⟨hh.1,hh.2.trans (restrict_box S ((feasible_iff _).mp hc)).2⟩
      have ht : 0 ≤ t i := ((economy D hd).range ((feasible_iff _).mp ha)).1 i.val
      exact (F.gain_le t b i).trans ((sub_le_self _ ht).trans ((F.range he).2 i))
    apply (gain_iff _ _ _ _ _).mpr
    intro j hj
    exact le_sub_iff_add_le.mp (F.gain_le t b ⟨j,(hS _).mpr hj⟩)
  exact ⟨⟨hb,fun b hh => (hhi b hh).trans hlo⟩,le_antisymm (hhi y hb) hlo⟩

end PublicGoods.Exact
