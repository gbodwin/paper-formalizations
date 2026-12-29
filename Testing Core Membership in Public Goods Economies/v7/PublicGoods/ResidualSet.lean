import PublicGoods.FlowRows
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n : ℕ}

theorem lp_sup {ι : Type} [Fintype ι] {x v u : Vec ι} {p : Price ι}
    (hp : Monotone p) (hv : v ∈ LP x p 0) (hu : u ∈ LP x p 0) :
    v ⊔ u ∈ LP x p 0 := by
  classical
  refine ⟨⟨hv.1.1.trans le_sup_left,sup_le hv.1.2 hu.1.2⟩,fun i hi => ?_,fun i => ?_⟩
  · simp [hv.2.1 i hi,hu.2.1 i hi]
  have transfer (b : Vec ι) (hb : b ∈ LP x p 0) (hl : b ≤ v ⊔ u) (he : (v ⊔ u) i = b i) :
      - (0 : ℝ) ≤ p (flow i (v ⊔ u)) := by
    refine (hb.2.2 i).trans (hp ?_)
    intro j k
    simp only [flow]
    apply sub_le_sub
    · split
      · exact hl k
      exact le_rfl
    split
    · subst k; exact he.le
    exact le_rfl
  rcases le_total (u i) (v i) with h|h
  · exact transfer v hv le_sup_left (max_eq_left h)
  exact transfer u hu le_sup_right (max_eq_right h)

theorem residual_iff (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (y : RV n) :
    let S := ids.toFinset
    feasibleRows ids (residualRows ids w x) y ↔ Free ids y ∧
      restrict S (liftQ x) - restrict S y ∈ LP (restrict S (liftQ x)) (price S w) 0 := by
  let S := ids.toFinset
  have hs (i : Fin n) : i ∈ S ↔ i ∈ ids := List.mem_toFinset
  simp only [feasibleRows,Holds,residualRows,List.forall_mem_append,List.forall_mem_map,
    ceiling_eval,lock_eval]
  constructor
  · rintro ⟨hy,hf,⟨hc,hl⟩,hr⟩
    refine ⟨hf,⟨sub_nonneg.mpr (fun i => sub_nonneg.mp (hc i ((hs i).mp i.prop))),
      sub_le_self _ (restrict_box S hy).1⟩,fun i hi => ?_,fun i => ?_⟩
    · rw [price_diag,Rat.cast_eq_zero] at hi
      have he := hl i ((hs i).mp i.prop)
      rw [ite_eq_left hi] at he
      exact sub_eq_zero.mpr (le_antisymm (by change liftQ x i.val ≤ y i.val; linarith)
        (sub_nonneg.mp (hc i ((hs i).mp i.prop))))
    rw [neg_zero,← flow_eval]
    exact hr i ((hs i).mp i.prop)
  rintro ⟨hf,hb,hl,hr⟩
  have hc (i : Fin n) (hi : i ∈ ids) : y i ≤ liftQ x i :=
    (sub_nonneg.mp hb.1) ⟨i,(hs i).mpr hi⟩
  have h0 (i : Fin n) : 0 ≤ y i := by
    by_cases h : i ∈ ids
    · have hh : liftQ x i - y i ≤ liftQ x i := hb.2 ⟨i,(hs i).mpr h⟩
      linarith
    exact (hf i h).ge
  refine ⟨⟨h0,fun i => ?_⟩,hf,⟨fun i hi => sub_nonneg.mpr (hc i hi),fun i hi => ?_⟩,fun i hi => ?_⟩
  · by_cases he : i ∈ ids
    · exact (hc i he).trans (((feasible_iff _).mp hx).2 i)
    simp [hf i he]
  · split
    next e =>
      have hv : liftQ x i - y i = 0 := hl ⟨i,(hs i).mpr hi⟩
        (by rw [price_diag,Rat.cast_eq_zero]; exact e)
      linarith
    simpa using h0 i
  let j : S := ⟨i,(hs i).mpr hi⟩
  have hp := hr j
  rw [neg_zero,← flow_eval] at hp
  exact hp

theorem residual_inf (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (hp : Monotone (price ids.toFinset w)) (y z : RV n)
    (hy : feasibleRows ids (residualRows ids w x) y)
    (hz : feasibleRows ids (residualRows ids w x) z) :
    feasibleRows ids (residualRows ids w x) (y ⊓ z) := by
  have hy := (residual_iff _ _ _ hx _).mp hy
  have hz := (residual_iff _ _ _ hx _).mp hz
  apply (residual_iff _ _ _ hx _).mpr
  refine ⟨fun i hi => by simp [hy.1 i hi,hz.1 i hi],?_⟩
  have he : restrict ids.toFinset (y ⊓ z) = restrict ids.toFinset y ⊓ restrict ids.toFinset z := rfl
  rw [he,sub_inf]
  exact lp_sup hp hy.2 hz.2
end PublicGoods.Exact
