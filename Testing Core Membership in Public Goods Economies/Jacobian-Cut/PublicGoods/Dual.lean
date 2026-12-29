import PublicGoods.Program
import Mathlib.Analysis.LocallyConvex.Separation

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods
variable {ι : Type} [Fintype ι]
abbrev Rows (ι : Type) := ι → Vec ι
abbrev Price (ι : Type) [Fintype ι] := StrongDual ℝ (Rows ι)
open scoped Classical

def diag (i : ι) : Rows ι := fun k j => if k = i ∧ j = i then 1 else 0
def flow (i : ι) (v : Vec ι) : Rows ι :=
  fun k j => (if k = i then v j else 0) - (if j = i then v j else 0)

namespace Economy
variable {E : Economy ι} {x : Vec ι} {p : Price ι}
def margin (E : Economy ι) (x : Vec ι) (Y : Rows ι) : Rows ι :=
  fun i j => if i = j then E.u (Y i) i - E.u x i else Y j j - Y i j

def Lower (E : Economy ι) (x : Vec ι) :=
  {m : Rows ι | ∃ Y : Rows ι, (∀ i, Y i ∈ Icc 0 x) ∧ ∀ i j, m i j < E.margin x Y i j}

theorem lower_open (E : Economy ι) (x : Vec ι) : IsOpen (E.Lower x) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro m ⟨Y,hY,hm⟩
  refine ⟨⋂ i, ⋂ j, {m : Rows ι | m i j < E.margin x Y i j}, ?_, ?_, ?_⟩
  · exact fun z hz => ⟨Y,hY,mem_iInter₂.mp hz⟩
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).comp (continuous_apply i)) continuous_const
  exact mem_iInter₂.mpr hm

theorem lower_convex (E : Economy ι) (hx : x ∈ Box) : Convex ℝ (E.Lower x) := by
  rintro m ⟨Y,hY,hm⟩ n ⟨Z,hZ,hn⟩ a b ha hb he
  refine ⟨a • Y + b • Z,fun i => (convex_Icc _ _) (hY i) (hZ i) ha hb he,?_⟩
  intro i j
  have hl : a * m i j + b * n i j < a * E.margin x Y i j + b * E.margin x Z i j := by
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hm i j).le ha)
        (mul_lt_mul_of_pos_left (hn i j) hb')
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hm i j) h)
      (mul_le_mul_of_nonneg_left (hn i j).le hb)
  refine hl.trans_le ?_
  by_cases h : i = j
  · subst j
    have sub : Icc 0 x ⊆ Box := Icc_subset_Icc le_rfl hx.2
    have hu := (E.conc i).2 (sub (hY i)) (sub (hZ i)) ha hb he
    simp only [margin, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith [congrArg (fun r => r * E.u x i) he]
  simp [margin,h]
  linarith

theorem no_margin (hx : x ∈ Box) (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    0 ∉ E.Lower x := by
  rintro ⟨Y,hY,h⟩
  let y := fun i => Y i i
  have hy : y ∈ Icc 0 x := ⟨fun i => (hY i).1 i,fun i => (hY i).2 i⟩
  have sub : Icc 0 x ⊆ Box := Icc_subset_Icc le_rfl hx.2
  apply hn y hy
  intro i
  have hle : Y i ≤ y := by
    intro j
    by_cases he : i = j
    · subst j; exact le_rfl
    exact (sub_pos.mp (show 0 < Y j j - Y i j by simpa [margin,he] using h i j)).le
  exact (sub_pos.mp (show 0 < E.u (Y i) i - E.u x i by simpa [margin] using h i i)).trans_le
    (E.own_mono (sub (hY i)) (sub hy) hle i rfl)

/-- An explicit convex feasibility problem in the finite-dimensional dual.
The last constraint is a family indexed by the compact product box. -/
def Prices (E : Economy ι) (x : Vec ι) :=
  {p : Price ι | (∀ m : Rows ι, (∀ i j, 0 < m i j) → 0 < p m) ∧
    ∀ Y : Rows ι, (∀ i, Y i ∈ Icc 0 x) → p (E.margin x Y) ≤ 0}

theorem prices_convex (E : Economy ι) (x : Vec ι) : Convex ℝ (E.Prices x) := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ a b ha hb he
  constructor
  · intro m hm
    change 0 < a * p m + b * q m
    rcases ha.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hp _ hm).le)
        (mul_pos (by linarith) (hq _ hm))
    exact add_pos_of_pos_of_nonneg (mul_pos h (hp _ hm)) (mul_nonneg hb (hq _ hm).le)
  exact fun Y hY => add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hp' _ hY))
    (mul_nonpos_of_nonneg_of_nonpos hb (hq' _ hY))

theorem prices_exist (hx : x ∈ Box) (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    (E.Prices x).Nonempty := by
  obtain ⟨p,hp⟩ := geometric_hahn_banach_open_point (E.lower_convex hx) (E.lower_open x)
    (no_margin hx hn)
  rw [map_zero] at hp
  have pos : ∀ m : Rows ι, (∀ i j, 0 < m i j) → 0 < p m := by
    intro m hm
    have h : -m ∈ E.Lower x := by
      refine ⟨fun _ => x,fun _ => ⟨hx.1,le_rfl⟩,fun i j => ?_⟩
      simpa [margin] using hm i j
    simpa using hp _ h
  refine ⟨p,pos,fun Y hY => ?_⟩
  have hp1 : 0 < p 1 := pos 1 (fun _ _ => zero_lt_one)
  apply le_of_forall_pos_le_add
  intro ε he
  have h : E.margin x Y - (ε / p 1) • (1 : Rows ι) ∈ E.Lower x := by
    refine ⟨Y,hY,fun i j => ?_⟩
    simpa using div_pos he hp1
  have hh := hp _ h
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp1.ne'] at hh
  linarith

theorem price_mono (hp : p ∈ E.Prices x) : Monotone p := by
  intro A B h
  by_contra! hbad
  have h1 := hp.1 1 (fun _ _ => zero_lt_one)
  let r := (p A - p B) / (2 * p 1)
  have hr : 0 < r := div_pos (sub_pos.mpr hbad) (by positivity)
  have hm : ∀ i j, 0 < (B - A + r • (1 : Rows ι)) i j :=
    fun i j => add_pos_of_nonneg_of_pos (sub_nonneg.mpr (h i j)) (by simpa using hr)
  have htt := hp.1 _ hm
  rw [map_add,map_sub,map_smul,smul_eq_mul] at htt
  have he : r * (2 * p 1) = p A - p B := div_mul_cancel₀ _ (by positivity)
  linarith

theorem row_bound (hp : p ∈ E.Prices x) (hx : 0 ≤ x) (i : ι)
    {y : Vec ι} (hy : y ∈ Icc 0 x) :
    p (flow i (x - y)) + (E.u y i - E.u x i) * p (diag i) ≤ 0 := by
  let Y : Rows ι := fun k => if k = i then y else x
  have hY : ∀ k, Y k ∈ Icc 0 x := by
    intro k; by_cases h : k = i
    · simpa [Y,h] using hy
    simpa [Y,h] using hx
  have he : E.margin x Y = flow i (x-y) + (E.u y i - E.u x i) • diag i := by
    ext k j
    by_cases h : k = i <;> by_cases h' : j = i <;> by_cases he : k = j <;>
      simp_all [margin,Y,flow,diag]
  have hh := hp.2 Y hY
  rwa [he,map_add,map_smul,smul_eq_mul] at hh
end Economy
end PublicGoods
