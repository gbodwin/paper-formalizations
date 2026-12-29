import PublicGoods.Queries
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {x : Vec ι} {p : Price ι}

/-- The entire numerical part of a proposed certificate. -/
def SimplePrice (p : Price ι) : Prop :=
    (∀ i j, 0 ≤ p (entry i j)) ∧ ∑ i, ∑ j, p (entry i j) = 1

theorem SimplePrice.mono (h : SimplePrice p) : Monotone p := by
  intro A B hab
  rw [entries p A,entries p B]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hab i j) (h.1 i j)

theorem SimplePrice.unit (h : SimplePrice p) : p 1 = 1 := by
  rw [entries p 1]
  simpa using h.2

def rowBox (x : Vec ι) : Set (Rows ι) := Icc 0 (fun _ => x)

omit [Fintype ι] in
theorem rowBox_iff {Y : Rows ι} : Y ∈ rowBox x ↔ ∀ i, Y i ∈ Icc 0 x :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

def score (E : Economy ι) (x : Vec ι) (p : Price ι) (Y : Rows ι) := p (E.margin x Y)

theorem score_concave (E : Economy ι) (hx : x ∈ Box) (hp : SimplePrice p) :
    ConcaveOn ℝ (rowBox x) (E.score x p) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro Y hy Z hz a b ha hb he
  unfold score
  rw [← map_smul,← map_smul,← map_add]
  apply hp.mono
  intro i j
  by_cases h : i = j
  · subst j
    have sub : Icc 0 x ⊆ Box := Icc_subset_Icc le_rfl hx.2
    have hu := (E.conc i).2 (sub (rowBox_iff.mp hy i)) (sub (rowBox_iff.mp hz i)) ha hb he
    simp only [margin, ↓reduceIte, Pi.add_apply, Pi.smul_apply,smul_eq_mul] at hu ⊢
    linarith [congrArg (fun t => t * E.u x i) he]
  simp [margin,h]
  linarith

theorem score_cont (E : Economy ι) (hx : x ∈ Box) (p : Price ι) :
    ContinuousOn (E.score x p) (rowBox x) := by
  apply p.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  by_cases h : i = j
  · subst j
    simp only [margin,↓reduceIte]
    exact ((continuous_apply i).comp_continuousOn
      (E.cont.comp (continuous_apply i).continuousOn (fun _ hy =>
        (Icc_subset_Icc le_rfl hx.2) (rowBox_iff.mp hy i)))).sub continuousOn_const
  simp only [margin,h,↓reduceIte]
  apply Continuous.continuousOn
  fun_prop
theorem baseline (E : Economy ι) (x : Vec ι) (p : Price ι) :
    E.score x p (fun _ => x) = 0 := by
  have he : E.margin x (fun _ => x) = 0 := by ext i j; simp [margin]
  rw [score,he,map_zero]

/-- One finite box optimization, with no price constraints on the solver. -/
def testPoint (O : Oracle) (E : Economy ι) (hx : x ∈ Box) (hp : SimplePrice p) :
    {Y // Y ∈ rowBox x ∧ IsMaxOn (E.score x p) (rowBox x) Y} :=
  O.solve (rowBox x) _ (convex_Icc _ _) (E.score_concave hx hp)
    (isCompact_Icc.exists_isMaxOn ⟨fun _ => x,rowBox_iff.mpr fun _ => ⟨hx.1,le_rfl⟩⟩
      (E.score_cont hx p))

theorem test_iff (hx : x ∈ Box) (hp : SimplePrice p) {Y : Rows ι}
    (hy : Y ∈ rowBox x) (hm : IsMaxOn (E.score x p) (rowBox x) Y) :
    E.score x p Y = 0 ↔ E.Multiplier x p 0 := by
  constructor
  · intro h
    refine ⟨hp.mono,hp.unit,fun Z hz => ?_⟩
    exact (show E.score x p Z ≤ E.score x p Y from hm (rowBox_iff.mpr hz)).trans h.le
  intro h
  exact le_antisymm (h.2.2 Y (rowBox_iff.mp hy)) ((E.baseline x p).ge.trans
    (hm (rowBox_iff.mpr fun _ => ⟨hx.1,le_rfl⟩)))

theorem certificate (O : Oracle) (E : Economy ι) (hx : x ∈ Box) (p : Price ι) :
    E.Multiplier x p 0 ↔ ∃ hp : SimplePrice p, E.score x p (testPoint O E hx hp).val = 0 := by
  constructor
  · intro h
    have hp : SimplePrice p := h.weights
    let Y := testPoint O E hx hp
    exact ⟨hp,(test_iff hx hp Y.prop.1 Y.prop.2).mpr h⟩
  rintro ⟨hp,he⟩
  let Y := testPoint O E hx hp
  exact (test_iff hx hp Y.prop.1 Y.prop.2).mp he

theorem separate (hx : x ∈ Box) (hp : SimplePrice p) (hn : ¬ E.Multiplier x p 0)
    {Y : Rows ι} (hy : Y ∈ rowBox x) (hm : IsMaxOn (E.score x p) (rowBox x) Y) :
    0 < E.score x p Y ∧ ∀ q, E.Multiplier x q 0 → E.score x q Y ≤ 0 := by
  refine ⟨lt_of_le_of_ne ?_ (fun h => hn ((test_iff hx hp hy hm).mp h.symm)),
    fun q h => h.2.2 Y (rowBox_iff.mp hy)⟩
  exact (E.baseline x p).ge.trans (hm (rowBox_iff.mpr fun _ => ⟨hx.1,le_rfl⟩))
end PublicGoods.Economy
