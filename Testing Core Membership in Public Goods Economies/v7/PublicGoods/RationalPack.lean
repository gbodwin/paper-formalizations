import PublicGoods.ResidualSet
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n : ℕ}

def packQ (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) : ℚ × QV n :=
  let y := bottom ids (residualRows ids w x)
  (∑ i ∈ ids.toFinset, y i,y)

def residualCheck (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (r : ℚ × QV n) :=
  decide (packQ ids w x = r)

def liftPack (r : ℚ × QV n) : ℝ × RV n := (r.1,liftQ r.2)

theorem unpack_rows (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (v : Vec ids.toFinset)
    (hv : v ∈ LP (restrict ids.toFinset (liftQ x)) (price ids.toFinset w) 0) :
    feasibleRows ids (residualRows ids w x)
      (pad ids.toFinset (restrict ids.toFinset (liftQ x) - v)) := by
  apply (residual_iff _ _ _ hx _).mpr
  refine ⟨fun i hi => pad_sup _ _ i (fun h => hi (List.mem_toFinset.mp h)),?_⟩
  have he (y : Vec ids.toFinset) : restrict ids.toFinset (pad ids.toFinset y) = y := by
    ext i
    exact pad_val _ _ i
  rw [he,sub_sub_cancel]
  exact hv

def acceptable (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (r : ℚ × QV n) :=
  let A := PackLP ids.toFinset (restrict ids.toFinset (liftQ x)) (price ids.toFinset w)
  liftPack r ∈ A ∧ IsMinOn Prod.fst A (liftPack r)

theorem least_pack (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (hp : Monotone (price ids.toFinset w)) :
    let r := liftPack (packQ ids w x)
    let A := PackLP ids.toFinset (restrict ids.toFinset (liftQ x)) (price ids.toFinset w)
    r ∈ A ∧ ∀ s ∈ A, r.2 ≤ s.2 := by
  let S := ids.toFinset
  let u := restrict S (liftQ x)
  let b := bottom ids (residualRows ids w x)
  have hu : 0 ≤ u := (restrict_box S ((feasible_iff _).mp hx)).1
  obtain ⟨hb,hm⟩ := bottom_spec ids (residualRows ids w x)
    ⟨_,unpack_rows ids w x hx 0 (lp_zero hu _)⟩ (residual_inf ids w x hx hp)
  obtain ⟨hf,hv⟩ := (residual_iff _ _ _ hx _).mp hb
  refine ⟨⟨u - restrict S (liftQ b),hv,?_⟩,?_⟩
  · change (mass (u - (u - restrict S (liftQ b))),pad S (u - (u - restrict S (liftQ b)))) =
      (((∑ i ∈ S, b i : ℚ) : ℝ),liftQ b)
    rw [sub_sub_cancel,Rat.cast_sum]
    refine Prod.ext ?_ (pad_restrict S (fun i hi => hf i (fun h => hi (List.mem_toFinset.mpr h))))
    exact (Finset.sum_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)
      (fun i => (b i : ℝ))).symm
  rintro _ ⟨v,hv',rfl⟩
  exact hm _ (unpack_rows ids w x hx v hv')

theorem packQ_spec (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (hp : Monotone (price ids.toFinset w)) (r : ℚ × QV n) :
    residualCheck ids w x r = true ↔ acceptable ids w x r := by
  obtain ⟨hb,hm⟩ := least_pack ids w x hx hp
  rw [residualCheck,decide_eq_true_eq]
  have cmp {s t : ℝ × RV n}
      (hs : s ∈ PackLP ids.toFinset (restrict ids.toFinset (liftQ x)) (price ids.toFinset w))
      (ht : t ∈ PackLP ids.toFinset (restrict ids.toFinset (liftQ x)) (price ids.toFinset w))
      (hl : s.2 ≤ t.2) : s.1 ≤ t.1 ∧ (t.1 ≤ s.1 → s = t) := by
    obtain ⟨v,_,rfl⟩ := hs
    obtain ⟨u,_,rfl⟩ := ht
    have hh : restrict ids.toFinset (liftQ x) - v ≤ restrict ids.toFinset (liftQ x) - u := by
      intro i
      simpa only [packed,pad_val] using hl i.val
    refine ⟨mass_strict.monotone hh,fun he => ?_⟩
    have eq := hh.eq_or_lt.resolve_right (fun h => (mass_strict h).not_ge he)
    unfold packed
    rw [eq]
  constructor
  · rintro rfl
    exact ⟨hb,fun _ ht => (cmp hb ht (hm _ ht)).1⟩
  rintro ⟨ht,hu⟩
  have he := (cmp hb ht (hm _ ht)).2 (hu hb)
  apply Prod.ext
  · exact Rat.cast_injective (α := ℝ) (congrArg Prod.fst he)
  ext j
  exact Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd he) j)

theorem packQ_ok (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (hp : Monotone (price ids.toFinset w)) : acceptable ids w x (packQ ids w x) :=
  (packQ_spec _ _ _ hx hp _).mp (decide_eq_true rfl)
end PublicGoods.Exact
